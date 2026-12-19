# SPDX-License-Identifier: Apache-2.0
"""runs the seed-compiler tests; prints the return code and the PASS count from unittest's own result"""
import sys, unittest, os, warnings
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, ".")
warnings.simplefilter("error", ResourceWarning)
r = unittest.TextTestRunner(verbosity=1).run(unittest.defaultTestLoader.loadTestsFromName("tests.test_rasin"))
bad = len(r.failures) + len(r.errors); rc = 0 if r.wasSuccessful() else 1
print("rc=%d PASS=%d/%d (failures %d, errors %d, skipped %d)" % (rc, r.testsRun - bad - len(r.skipped), r.testsRun, len(r.failures), len(r.errors), len(r.skipped)))
sys.exit(rc)
