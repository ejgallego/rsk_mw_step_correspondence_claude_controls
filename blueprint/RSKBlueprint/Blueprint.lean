import Verso
import VersoManual
import VersoBlueprint
import VersoBlueprint.Commands.Graph
import VersoBlueprint.Commands.Summary
import RSKBlueprint.Chapters.Foundations
import RSKBlueprint.Chapters.DepthAndKStep
import RSKBlueprint.Chapters.MW

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Blueprint: Proposition 3.3(2) of the RSK–MW paper" =>

This Blueprint tracks everything from the paper (`RSK040521.tex`, "final
version submitted May 4, 2021") that is needed to state and prove
*Proposition 3.3(2)* (label `lem: main2`, part `part: cm1`): for a nonzero
multisegment $`\mathfrak{m}` with
$`\min\mathfrak{m}<\min\lambda(\mathfrak{m})`, the set
$`I_{\sharp}=\{i^{\#}: i\in I^{*}\}` is a set of leading indices for the
derived multisegment $`\mathfrak{m}'`, and consequently
$`\Delta^{\circ}(\mathfrak{m})=\Delta^{\circ}(\mathfrak{m}')`.

The graph is restricted to the dependency cone of that statement: §2.1
vocabulary, the depth machinery and one RSK step from §2.2.2 (Lemma 2.1,
equation (2.4), Lemma 2.2), the Mœglin–Waldspurger definitions from §3.1, and
part (1) of the same proposition. Neighboring results that are *not* needed —
Corollary 2.3, Proposition 2.4 (`prop: imgRSK`), Lemma 2.6 (`lem: sc`), and
Lemma 3.1 (`lem: pre1`, used only in part (3)) — are intentionally omitted.

Nodes tagged `formalized` already have Lean counterparts in `RSKStep/`
(the parent Lean project, `lean_proof_final`); nodes tagged `todo` are the
remaining work, with the target itself tagged `target`.

{include 0 RSKBlueprint.Chapters.Foundations}
{include 0 RSKBlueprint.Chapters.DepthAndKStep}
{include 0 RSKBlueprint.Chapters.MW}

# Dependency graph

{blueprint_graph}

# Summary

{blueprint_summary}
