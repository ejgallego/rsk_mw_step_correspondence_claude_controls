import Verso
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Depth and one step of RSK (§2.2.2)" =>

This chapter covers the machinery of §2.2.2 of the paper: the depth function,
Lemma 2.1 (`lem: ib`), admissible enumerations, the map
$`\mathcal{K}(\mathfrak{m})=(\lambda(\mathfrak{m}),\mathfrak{m}')` of one RSK
step, equation (2.4) (`eq: del'del`), and Lemma 2.2 (`lem: id`). All of it
is formalized in `RSKStep/`; the file
`RSKStep/Lemmas/Main.lean` additionally proves that $`\lambda(\mathfrak{m})` is a
ladder dominating $`\mathfrak{m}'` (`isLadder_ell`, `ell_dominates_der`),
which is not itself needed for Proposition 3.3(2).

:::group "rsk_step_core"
The depth function, its basic properties (Lemma 2.1), and one step of the RSK
algorithm (Lemma 2.2 and equation (2.4)).
:::

:::definition "depth" (parent := "rsk_step_core") (tags := "formalized")
Fix a nonzero {uses "multisegment"}[] $`\mathfrak{m}=\sum_{i\in I}\Delta_i`.
The *depth* $`\mathfrak{d}(i)=\mathfrak{d}_{\mathfrak{m}}(i)` of $`i\in I` is
the maximal number of segments in a {uses "ladder"}[] sub-multisegment of
$`\mathfrak{m}` ending with $`\Delta_i`, minus one:
$$`\mathfrak{d}(i)=\max\{j: \exists\, i_0=i,i_1,\dots,i_j\in I
\text{ with } \Delta_{i_r}\ll\Delta_{i_{r+1}},\ r=0,\dots,j-1\}.`
We write $`d(\mathfrak{m})=\max_{i\in I}\mathfrak{d}(i)`. Segments of equal
depth are nested.

*Lean*: `depth` and `maxDepth` in `RSKStep/Defs/Depth.lean` (defined on the
segment rather than the index: `depth m s`), with `depth_lt_of_ll`,
`nested_of_depth_eq`, `exists_depth_eq`, … in `RSKStep/Lemmas/Depth.lean`.
:::

:::lemma_ "lem_ib_1" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(1)* (`lem: ib`, `itm: ib-first`). For any $`i\in I` and
$`0\le k<\mathfrak{d}(i)` (see {uses "depth"}[]) there exists $`i'\in I` such
that $`\Delta_i\ll\Delta_{i'}` and $`\mathfrak{d}(i')=k`.

*Lean*: `exists_ll_of_lt_depth` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_1"
Truncate a maximal ladder above $`\Delta_i`.
:::

:::lemma_ "lem_ib_2" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(2)*. If $`b(\Delta_i)<b(\Delta_j)` and
$`\mathfrak{d}(i)\le\mathfrak{d}(j)` (see {uses "depth"}[]), then
$`\Delta_j\subsetneq\Delta_i`.

*Lean*: `ssubset_of_b_lt_of_depth_le` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_2"
Either $`\Delta_i\ll\Delta_j`, forcing $`\mathfrak{d}(i)>\mathfrak{d}(j)` —
impossible — or $`e(\Delta_j)\le e(\Delta_i)`, giving the strict inclusion.
:::

:::lemma_ "lem_ib_2a" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(2a)* (the paper's part 3; the Lean code calls it `2a`). If $`b(\Delta_i)\le b(\Delta_j)` and
$`\mathfrak{d}(i)<\mathfrak{d}(j)` (see {uses "depth"}[]), then
$`\Delta_j\subsetneq\Delta_i`.

*Lean*: `ssubset_of_b_le_of_depth_lt` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_2a"
Reduce to {uses "lem_ib_2"}[] using that equal begins with
$`e(\Delta_i)<e(\Delta_j)` would force
$`\mathfrak{d}(j)\le\mathfrak{d}(i)`.
:::

:::lemma_ "lem_ib_3" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(3)* (the paper's part 4). If $`e(\Delta_i)<e(\Delta_j)` and
$`\mathfrak{d}(i)\le\mathfrak{d}(j)` (see {uses "depth"}[]), then
$`\Delta_i\subsetneq\Delta_j`.

*Lean*: `ssubset_of_e_lt_of_depth_le` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_3"
Analogous to {uses "lem_ib_2"}[], with the roles of begins and ends swapped.
:::

:::lemma_ "lem_ib_4" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(4)* (the paper's part 5). If $`e(\Delta_i)\le e(\Delta_j)` and
$`\mathfrak{d}(i)<\mathfrak{d}(j)` (see {uses "depth"}[]), then
$`\Delta_i\subsetneq\Delta_j`.

*Lean*: `ssubset_of_e_le_of_depth_lt` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_4"
Analogous to {uses "lem_ib_2a"}[], reducing to {uses "lem_ib_3"}[].
:::

:::lemma_ "lem_ib_6" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.1(6)* (`itm: ib-second`). Let $`i_1,i_2\in I` with
$`\mathfrak{d}(i_1)=\mathfrak{d}(i_2)` and
$`\Delta_{i_2}\subset\Delta_{i_1}` (see {uses "depth"}[]). Then for any
$`i\in I` with $`\Delta_{i_2}\subsetneq\Delta_i\subsetneq\Delta_{i_1}` and
$`\mathfrak{d}(i)\ge\mathfrak{d}(i_1)`, there exists $`j\in I` with
$`\Delta_{i_2}\subsetneq\Delta_j\subsetneq\Delta_{i_1}` and
$`\mathfrak{d}(j)=\mathfrak{d}(i_1)`.

*Lean*: `exists_between_of_depth_ge` in `RSKStep/Lemmas/Depth.lean`.
:::

:::proof "lem_ib_6"
If $`\mathfrak{d}(i)=\mathfrak{d}(i_1)` take $`j=i`; otherwise apply
{uses "lem_ib_1"}[] to get $`j` with $`\Delta_i\ll\Delta_j` at depth
$`\mathfrak{d}(i_1)`, and conclude by {uses "lem_ib_2"}[] and
{uses "lem_ib_3"}[].
:::

:::definition "admissible_enumeration" (parent := "rsk_step_core") (tags := "formalized")
For each $`k=0,\dots,d(\mathfrak{m})`, an *admissible enumeration* of the
fiber $`\mathfrak{d}^{-1}(k)` (see {uses "depth"}[]) is an ordering
$`\{i^k_1,\dots,i^k_l\}` such that
$`\Delta_{i^k_1}\supset\dots\supset\Delta_{i^k_l}` (possible since segments
of equal depth are nested); set $`j_k:=i^k_l`.

*Lean*: `fiber` and `fiberList` in `RSKStep/Defs/Depth.lean`; their lemmas
are in `RSKStep/Lemmas/Fiber.lean`. The formalization
fixes the *canonical* admissible enumeration (sorted by the linear order on
`Segment`), with `fiberList_subset_of_le`, `fiberList_b_mono`,
`fiberList_e_anti`, `not_between_adjacent`, `sum_fiber_eq`.
*Caveat*: the paper allows an arbitrary admissible enumeration, and
Proposition 3.3(3) explicitly compares different choices; for parts (1)–(2)
the canonical choice suffices, but statements about "a set of leading
indices" must be phrased so they are invariant under the choice.
:::

:::definition "vee_involution" (parent := "rsk_step_core") (tags := "formalized")
Given an {uses "admissible_enumeration"}[] of each fiber, $`i\mapsto i^{\vee}`
is the permutation of $`I` whose cycles are
$`(i^k_1,\dots,i^k_l)`, $`k=0,\dots,d(\mathfrak{m})` — i.e. the cyclic shift
along each fiber, sending $`i^k_r\mapsto i^k_{r+1}` and
$`i^k_l\mapsto i^k_1`.

*Lean*: implicit — the index-free formalization never constructs the
permutation; wherever the paper pairs $`i` with $`i^{\vee}` the code pairs
consecutive entries `(fiberList m k)[r]`, `(fiberList m k)[r+1]` (and the
wrap-around pair is handled by `ladderSeg`). A Lean statement of Proposition
3.3(2) can keep this style, but the *distinguished index* bookkeeping below
needs positions in `fiberList` to play the role of indices.
:::

:::definition "k_step" (parent := "rsk_step_core") (tags := "formalized")
(Equations (2.1a)–(2.1c), `def: Vien`.) With notation as in
{uses "vee_involution"}[], define
$$`\Delta_i'=[b(\Delta_i),\,e(\Delta_{i^{\vee}})],\qquad
I^{\natural}=\{j_0,\dots,j_{d}\},\qquad I'=I\setminus I^{\natural},`
$$`\lambda(\mathfrak{m})=\sum_{i\in I^{\natural}}\Delta_i'
\qquad\text{(the highest ladder)},\qquad
\mathfrak{m}'=\sum_{i\in I'}\Delta_i'
\qquad\text{(the derived multisegment)}.`
One step of RSK is
$`\mathcal{K}(\mathfrak{m})=(\lambda(\mathfrak{m}),\mathfrak{m}')`.

*Lean*: `ladderSeg`, `derList`, `ellList`, `ell`, `der`, `Kmap` in
`RSKStep/Defs/KStep.lean` (the paper's $`\lambda(\mathfrak{m})` is `ell m`, and
$`\mathfrak{m}'` is `der m`); `RSKStep/Lemmas/Main.lean` proves `isLadder_ell` and
`ell_dominates_der`.
:::

:::lemma_ "eq_derived_end" (parent := "rsk_step_core") (tags := "formalized")
*Equation (2.4)* (`eq: del'del`). For every $`i\in I'` (see
{uses "k_step"}[]) we have $`e(\Delta_i')\le e(\Delta_i)`.

*Lean*: `der_e_le_source_e` in `RSKStep/Lemmas/KStep.lean`.
:::

:::proof "eq_derived_end"
Immediate from the antitonicity of ends along an
{uses "admissible_enumeration"}[] (`fiberList_e_anti`).
:::

:::lemma_ "lem_id_1" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.2(1)* (`lem: id`, `itm: id1`). Suppose $`i,j\in I` satisfy
$`\Delta_{i^{\vee}}\subsetneq\Delta_j\subsetneq\Delta_i` (see
{uses "vee_involution"}[]). Then $`\mathfrak{d}(j)<\mathfrak{d}(i)`; in
particular $`b(\Delta_j)>b(\Delta_i)`.

*Lean*: `depth_lt_of_between` in `RSKStep/Lemmas/KStep.lean`.
:::

:::proof "lem_id_1"
If $`\mathfrak{d}(j)\ge\mathfrak{d}(i)`, then by {uses "lem_ib_6"}[] we may
assume $`\mathfrak{d}(j)=\mathfrak{d}(i)`, contradicting that
$`\Delta_{i^{\vee}}` is adjacent to $`\Delta_i` in the admissible
enumeration. The last claim follows from {uses "lem_ib_2a"}[].
:::

:::lemma_ "lem_id_2" (parent := "rsk_step_core") (tags := "formalized")
*Lemma 2.2(2)* (`itm: id2`). Suppose $`b(\Delta_j)>b(\Delta_i)` and
$`e(\Delta_i')<e(\Delta_j)` for some $`i,j\in I` (see {uses "k_step"}[]).
Then $`\mathfrak{d}(j)<\mathfrak{d}(i)`.

*Lean*: `depth_lt_of_b_gt_of_der_e_lt` in `RSKStep/Lemmas/KStep.lean`.
:::

:::proof "lem_id_2"
Otherwise {uses "lem_ib_2"}[] and {uses "lem_ib_3"}[] give
$`\Delta_{i^{\vee}}\subsetneq\Delta_j\subsetneq\Delta_i`, contradicting
{uses "lem_id_1"}[].
:::

:::lemma_ "lem_id_3" (parent := "rsk_step_core") (tags := "formalized") (effort := "small") (priority := "high")
*Lemma 2.2(3)* (`itm: id3`). Suppose $`b(\Delta_j)\ge b(\Delta_i)` and
$`e(\Delta_i')\le e(\Delta_j)` for some $`i,j\in I` (see {uses "k_step"}[]).
Then $`\mathfrak{d}(j)\le\mathfrak{d}(i)`.

*Lean*: `depth_le_of_b_ge_of_der_e_le` in `RSKStep/Lemmas/KStep.lean` — the
weak-inequality companion of `depth_lt_of_b_gt_of_der_e_lt`; it is applied
three times in the proof of Proposition 3.3(2).
:::

:::proof "lem_id_3"
As for {uses "lem_id_2"}[], using {uses "lem_ib_2a"}[] and
{uses "lem_ib_4"}[] in place of parts (2) and (4), and concluding via
{uses "lem_id_1"}[].
:::
