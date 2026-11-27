"""Fusion script: check the FSAE rules on the active design and open the audit page.

Run from Fusion (Utilities > Scripts and Add-Ins). It exports the active design,
runs the Lean checker (chassis-check, built with `lake build chassis-check`),
shows a summary, and opens the audit page in the browser.

An MCP agent should call the same function directly:

    import sys; sys.path.insert(0, "<repo>/fusion/FSAEExport")
    from fsae_export.check import check_rules
    print(check_rules().text())
"""

import os
import sys
import traceback
import webbrowser

import adsk.core

_HERE = os.path.dirname(os.path.abspath(__file__))
_EXPORT = os.path.join(os.path.dirname(_HERE), "FSAEExport")
if _EXPORT not in sys.path:
    sys.path.insert(0, _EXPORT)

# Fusion keeps modules loaded between runs; drop ours so edits take effect.
for _name in [m for m in sys.modules if m == "fsae_export" or m.startswith("fsae_export.")]:
    del sys.modules[_name]

from fsae_export.check import CheckerError, check_rules  # noqa: E402

MAX_LINES = 40


def summary(result) -> str:
    lines = result.text(tightest=3).splitlines()
    if len(lines) > MAX_LINES:
        lines = lines[:MAX_LINES] + ["...", "(the audit page has the full report)"]
    return "\n".join(lines)


def run(context):
    ui = adsk.core.Application.get().userInterface
    try:
        result = check_rules()
        ui.messageBox(summary(result))
        if result.audit_path:
            webbrowser.open("file://" + os.path.abspath(result.audit_path))
    except CheckerError as e:
        ui.messageBox("The rule check could not run:\n\n" + str(e))
    except Exception:
        ui.messageBox("The rule check failed with an unexpected error:\n\n" + traceback.format_exc())
