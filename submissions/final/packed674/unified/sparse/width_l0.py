"""Width-sensitive 130000-agreement profile of the same 17/11/9 wire."""
from pathlib import Path

import eleven_domain as base

SCHEDULE = ((1 << 23, 130000, 678, 17), *base.SCHEDULE[1:])
NEW = (267698353477, *base.NEW[1:])
NONCE_WIDTHS = base.NONCE_WIDTHS
LIMITS = Path(__file__).with_name("adaptive_limits_130.json")
