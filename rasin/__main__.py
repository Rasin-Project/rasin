# SPDX-License-Identifier: Apache-2.0
"""`python -m rasin ...` runs the command line."""
import sys
from .cli import main

sys.exit(main())
