"""Export a tagged Fusion chassis model to design.json.

Fusion-free modules (`core`, `validate`, `jsonout`, `numbers`, `geometry`,
`contract`, `model`, `check`, `audit`, `provenance`) can be imported anywhere.
`fusion_adapter`, `tagging` and `drawing` need Fusion's `adsk` package;
`check.check_rules` imports `fusion_adapter` when called.
"""

__version__ = "1.0.0"
