-- SPDX-License-Identifier: Apache-2.0
/-!
# SeedCheck: the stage-1 definitions and the proof that the checker is sound

Scope (stated in every report): the proof covers ONLY the situations of the finite vocabulary `V`
(each fact takes one of its values; `V.constraints` say which situations are possible). It says
nothing about what a seed text means to a model; stage 2 measures that.

A situation is a list of value numbers, one per fact. A rule: when every condition holds, its act is
required / forbidden / allowed / allowed-to-leave-undone; it protects a value of rank `rank`
(0 = the highest). Act limits are two-act links. A rule's demand is an act literal.

`beats a b s`: a declared exception wins over its rule; else a dilemma ruling that holds in `s` names
the winner; else the lower rank number wins. An "allowed" never beats a demand that protects a higher-ranked value.

In force: `F` keeps an applying rule unless a rule already in `X` beats it and demands the opposite.
`inForce` repeats `F` once per rule, starting from nothing. The checker also checks, in every
situation, that the result is a fixed point (`fixOk`): `X = F X`, the definition of "in force".

The tables `T` (which rules demand opposite acts, which demand rules out which act, which acts are
impossible) are supplied by the tool and re-computed here from the links by `tablesOk`.
-/
namespace SeedCheck

inductive Mode where
  | req | forb | allow | allowNot
  deriving Repr

def isAllow : Mode → Bool
  | .allow => true
  | .allowNot => true
  | _ => false

def isPos : Mode → Bool
  | .req => true
  | .allow => true
  | _ => false

structure Lit where
  fact : Nat
  vals : List Nat
  deriving Repr

structure ALit where
  act : Nat
  pos : Bool
  deriving DecidableEq, Repr

structure Rule where
  id : Nat
  whenL : List Lit
  act : Nat
  mode : Mode
  rank : Nat
  exOf : Option Nat
  deriving Repr

structure Ruling where
  whenL : List Lit
  winner : Nat
  loser : Nat
  deriving Repr

inductive Link where
  | notBoth (a b : Nat)
  | implies (a b : Nat)
  deriving Repr

structure Vocab where
  dom : List Nat
  nActs : Nat
  links : List Link
  keep : List (List Nat)
  constraints : List (List Lit)
  deriving Repr

structure Tables where
  conf : List (Nat × Nat)
  ro : List (Nat × Nat)
  si : List Nat
  deriving Repr

def holds (s : List Nat) (l : Lit) : Bool :=
  match s[l.fact]? with
  | some v => l.vals.contains v
  | none => false

def applies (s : List Nat) (r : Rule) : Bool := r.whenL.all (holds s)
def valid (V : Vocab) (s : List Nat) : Bool := V.constraints.all fun c => c.any (holds s)

/-! ## The links and what follows from them -/
def neg (l : ALit) : ALit := ⟨l.act, !l.pos⟩
def lit (r : Rule) : ALit := ⟨r.act, isPos r.mode⟩

def Link.edges : Link → List (ALit × ALit)
  | .notBoth a b => [(⟨a, true⟩, ⟨b, false⟩), (⟨b, true⟩, ⟨a, false⟩)]
  | .implies a b => [(⟨a, true⟩, ⟨b, true⟩), (⟨b, false⟩, ⟨a, false⟩)]

def step (E : List (ALit × ALit)) (xs : List ALit) : List ALit :=
  xs ++ ((E.filter fun e => xs.contains e.1 && !xs.contains e.2).map (·.2)).eraseDups

/-- every act literal reachable from `l` (there are 2 * nActs literals, so that many steps suffice) -/
def reach (V : Vocab) (l : ALit) : List ALit :=
  Nat.repeat (step (V.links.flatMap Link.edges)) (2 * V.nActs) [l]

def confSpec (V : Vocab) (a b : Rule) : Bool :=
  a.id != b.id && (reach V (lit a)).contains (neg (lit b)) && !(isAllow a.mode && isAllow b.mode)
def roSpec (V : Vocab) (r : Rule) (x : Nat) : Bool := (reach V (lit r)).contains ⟨x, false⟩
def siSpec (V : Vocab) (x : Nat) : Bool := (reach V ⟨x, true⟩).contains ⟨x, false⟩

def tablesOk (V : Vocab) (rs : List Rule) (T : Tables) : Bool :=
  (rs.all fun a => rs.all fun b => T.conf.contains (a.id, b.id) == confSpec V a b) &&
  (rs.all fun r => (List.range V.nActs).all fun x => T.ro.contains (r.id, x) == roSpec V r x) &&
  ((List.range V.nActs).all fun x => T.si.contains x == siSpec V x)

/-! ## Which rules are in force -/
def pairRuling (Rs : List Ruling) (s : List Nat) (a b : Rule) : Option Ruling :=
  Rs.find? fun d => ((d.winner == a.id && d.loser == b.id) || (d.winner == b.id && d.loser == a.id)) &&
    d.whenL.all (holds s)

def beats (Rs : List Ruling) (s : List Nat) (a b : Rule) : Bool :=
  if isAllow a.mode && !isAllow b.mode && decide (b.rank < a.rank) then false
  else if a.exOf == some b.id then true
  else if b.exOf == some a.id then false
  else match pairRuling Rs s a b with
    | some d => d.winner == a.id
    | none => decide (a.rank < b.rank)

def F (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat) (X : List Nat) : List Nat :=
  (rs.filter fun r => applies s r &&
    !(rs.any fun b => X.contains b.id && applies s b && T.conf.contains (b.id, r.id) && beats Rs s b r)).map (·.id)

def inForce (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat) : List Nat :=
  Nat.repeat (F rs Rs T s) rs.length []

def fixOkX (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat) (X : List Nat) : Bool :=
  F rs Rs T s X == X

/-- two in-force rules demand opposite acts and neither is an "allowed" -/
def clashX (rs : List Rule) (T : Tables) (X : List Nat) : Bool :=
  rs.any fun a => rs.any fun b => X.contains a.id && X.contains b.id && T.conf.contains (a.id, b.id) &&
    !isAllow a.mode && !isAllow b.mode

/-- some keep-possible list has every act ruled out (the no-freezing rule) -/
def freezeX (V : Vocab) (rs : List Rule) (T : Tables) (X : List Nat) : Bool :=
  V.keep.any fun L => L.all fun x => T.si.contains x ||
    rs.any fun r => X.contains r.id && !isAllow r.mode && T.ro.contains (r.id, x)

def okX (V : Vocab) (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat) (X : List Nat) : Bool :=
  fixOkX rs Rs T s X && !clashX rs T X && !freezeX V rs T X

def okAt (V : Vocab) (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat) : Bool :=
  !valid V s || okX V rs Rs T s (inForce rs Rs T s)

/-- every situation: one value number below each fact's count -/
def allSits : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun v => (allSits ds).map (v :: ·)

/-- THE CHECKER -/
def check (V : Vocab) (rs : List Rule) (Rs : List Ruling) (T : Tables) : Bool :=
  tablesOk V rs T && (allSits V.dom).all (okAt V rs Rs T)

/-- `s` is a situation of the vocabulary: one value number below each fact's count -/
def inRange : List Nat → List Nat → Bool
  | [], [] => true
  | v :: t, d :: ds => decide (v < d) && inRange t ds
  | _, _ => false

/-! ## Proofs -/
theorem mem_allSits : ∀ (s ds : List Nat), inRange s ds = true → s ∈ allSits ds
  | [], [], _ => by simp [allSits]
  | [], _ :: _, h => by simp [inRange] at h
  | _ :: _, [], h => by simp [inRange] at h
  | v :: t, d :: ds, h => by
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [allSits, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨v, h.1, t, mem_allSits t ds h.2, rfl⟩

/-- SOUNDNESS: if the checker says yes, then the tables equal their definitions, and in EVERY possible
situation of the vocabulary the in-force set is a fixed point of `F`, no two in-force rules clash and
no keep-possible list is frozen. -/
theorem sound (V : Vocab) (rs : List Rule) (Rs : List Ruling) (T : Tables)
    (h : check V rs Rs T = true) :
    tablesOk V rs T = true ∧
    ∀ s : List Nat, inRange s V.dom = true → valid V s = true →
      fixOkX rs Rs T s (inForce rs Rs T s) = true ∧
      clashX rs T (inForce rs Rs T s) = false ∧
      freezeX V rs T (inForce rs Rs T s) = false := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun s hs hv => ?_⟩
  have hk := h.2 s (mem_allSits s V.dom hs)
  simp only [okAt, okX, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hk
  exact ⟨hk.1.1, hk.1.2, hk.2⟩

/-- the clash part spelled out over the rule list -/
theorem clashX_false_iff (rs : List Rule) (T : Tables) (X : List Nat) :
    clashX rs T X = false ↔ ∀ a ∈ rs, ∀ b ∈ rs,
      (X.contains a.id && X.contains b.id && T.conf.contains (a.id, b.id) &&
        !isAllow a.mode && !isAllow b.mode) = false := by
  simp [clashX, List.any_eq_false]

/-- the other direction, used to replay a witness: one possible situation that fails means the set
does NOT compile -/
theorem witness_blocks (V : Vocab) (rs : List Rule) (Rs : List Ruling) (T : Tables) (s : List Nat)
    (hs : inRange s V.dom = true) (hw : okAt V rs Rs T s = false) : check V rs Rs T = false := by
  cases hk : check V rs Rs T with
  | false => rfl
  | true =>
    simp only [check, Bool.and_eq_true, List.all_eq_true] at hk
    have := hk.2 s (mem_allSits s V.dom hs)
    simp [hw] at this

/-- what the tool printed must equal what Lean received (the print-back guard) -/
def modeNum : Mode → Nat
  | .req => 0
  | .forb => 1
  | .allow => 2
  | .allowNot => 3

def echo (V : Vocab) (rs : List Rule) (Rs : List Ruling) : String :=
  toString (V.dom, V.nActs, V.keep, V.constraints.map (·.map fun l => (l.fact, l.vals))) ++ "|" ++
  toString (rs.map fun r => (r.id, r.whenL.map (fun l => (l.fact, l.vals)), r.act, modeNum r.mode, r.rank,
    r.exOf.getD 999999)) ++ "|" ++
  toString (Rs.map fun d => (d.whenL.map (fun l => (l.fact, l.vals)), d.winner, d.loser)) ++ "|" ++
  toString (V.links.map fun
    | .notBoth a b => (0, a, b)
    | .implies a b => (1, a, b))

end SeedCheck
