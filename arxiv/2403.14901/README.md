# `arxiv-2403.14901`: Functions on a Convex Set Which Are Both $\omega$-Semiconvex and $\omega$-Semiconcave II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Václav Kryštof,
*Functions on a convex set which are both $\omega$-semiconvex and $\omega$-semiconcave II*
(`arXiv:2403.14901v1`, `main.tex`).

## Formalization Notes

Formalization of Václav Kryštof,
*Functions on a convex set which are both $\omega$-semiconvex and $\omega$-semiconcave II*
(`arXiv:2403.14901v1`,
`main.tex`).

Every formalizable theorem, proposition, lemma, and corollary in the compiled preprint holds as
stated (Theorem 5.5, Theorem 1.1, Corollary 1.2, Proposition 4.4, Lemma 2.5, Lemma 2.10,
Lemma 2.12, Lemma 2.13, Lemma 2.14, Lemma 3.4, Lemma 3.5, Lemma 3.6, Lemma 3.7, Lemma 4.1,
Lemma 4.2, Lemma 4.3, Remark 5.1, Lemma 5.2, Lemma 5.3). One minor discrepancy occurs inside the
proof of Theorem 5.5, Case (a), together with a minor typographical slip in the proof of
Lemma 5.2 (ii) (recorded below as a formalization note).

---

### Statement Discrepancy 1: Full-Ray Shift Inclusion in Case (a) (Theorem 5.5, Equation (39))

1. **Source location**: `main.tex` (`arXiv:2403.14901v1`), Section 5,
   proof of Theorem 5.5, Case (a), displayed equation (39) (lines
   897–900):
   > (a) $-(1,0)\notin \operatorname{rec}(L(G))$: Then it follows (see the proof of
   > [KZ, Proposition 5.13]) from (38) that there exist $b\in\mathbb{R}^2$ and a concave
   > $\eta:(0,\infty)\to(0,\infty)$ such that $\lim_{x\to\infty}\eta(x)/x=0$ and
   > $$\{(x,0)\in\mathbb{R}^2:x>0\}\subset L(G)+b\subset G_0:=\{(x,y)\in\mathbb{R}^2:x>0,\;|y|<\eta(x)\}.$$

2. **Why the displayed double inclusion does not hold as stated**:
   For a planar open convex set $H = L(G)$ satisfying $(1,0)\in\mathrm{rec}(H)$,
   $-(1,0)\notin\mathrm{rec}(H)$, and $\mathrm{rec}(H)\subseteq\mathrm{span}\{(1,0)\}$, the shift
   $b = (b_0, b_1)$ must put $H + b$ into the right half-plane $\{x > 0\}$, which imposes
   $b_0 \ge -\inf_{(u,v)\in H} u$. However, $(0,\infty)\times\{0\} \subset H + b$ simultaneously
   requires $(t - b_0, -b_1) \in H$ for **every** $t > 0$, forcing $u = -b_0$ to lie on the
   leftmost horizontal slice at height $y = -b_1$ even though points of $H$ at other heights $y$ may
   have strictly smaller first coordinates than the points on the horizontal slice $\{y = -b_1\}$.

   Explicitly, consider the parabolic half-domain
   $$G = \{(u, v) \in \mathbb{R}^2 \mid v > 0,\; v^2 < u\}$$
   with $L = \mathrm{id}_{\mathbb{R}^2}$. Here $G$ is open, convex, unbounded, and contains no
   translated cone with nonempty interior; its recession cone is $[0,\infty) \times \{0\}$, so
   $(1,0) \in \mathrm{rec}(G) \subseteq \mathrm{span}\{(1,0)\}$ and $-(1,0) \notin \mathrm{rec}(G)$.
   Suppose $(0,\infty)\times\{0\} \subset G + (b_0, b_1)$ and $G + (b_0, b_1) \subset G_0$.
   - Since $(1, 0) \in G + (b_0, b_1)$, we have $(1 - b_0, -b_1) \in G$, so $-b_1 > 0$, hence
     $b_1 < 0$ and $b_1^2 > 0$.
   - Since $(b_1^2 / 2, 0) \in G + (b_0, b_1)$, we have $(b_1^2 / 2 - b_0, -b_1) \in G$, so
     $b_1^2 < b_1^2 / 2 - b_0$, giving $b_0 < -b_1^2 / 2 < 0$.
   - Taking $r = -b_0 > 0$ and $y = \min(1/2, r/2) > 0$, we have $(r/2, y) \in G$ (since
     $y^2 \le \frac{1}{2}\cdot\frac{r}{2} < \frac{r}{2}$), yet the shifted point
     $(r/2 + b_0, y + b_1)$ has first coordinate $r/2 + b_0 = b_0 / 2 < 0$, contradicting
     $G + b \subset G_0 \subset \{x > 0\}$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2403_14901/MainTheorem.lean`):
   - `Papers.arxiv_2403_14901.parabolicHalfDomain`: $\{p \in \mathbb{R}^2 \mid 0 < p_1 \land p_1^2 < p_0\}$.
   - `Papers.arxiv_2403_14901.parabolicHalfDomain_satisfies_main_hypotheses`: proves openness, convexity,
     unboundedness, absence of translated cones, $(1,0) \in \mathrm{rec}(G)$, and
     $-(1,0) \notin \mathrm{rec}(G)$.
   - `Papers.arxiv_2403_14901.no_full_ray_shift_of_parabolic_half_domain`: proves all recession-cone conditions for
     $L = \mathrm{id}$ alongside
     `¬ ∃ b η, (∀ x > 0, (x, 0) ∈ (fun p ↦ p + b) '' parabolicHalfDomain) ∧ (fun p ↦ p + b) '' parabolicHalfDomain ⊆ planarEtaDomain η`.

4. **Amended argument preserving Theorem 5.5**:
   Shifting $H = L(G)$ instead to guarantee a half-ray $[x_1, \infty) \times \{0\} \subset H + b$ for
   some $x_1 > 0$ while maintaining $H + b \subset \{(x, y) \in \mathbb{R}^2 \mid x > 0,\; |y| < \eta(x)\}$
   with concave $\eta : (0, \infty) \to (0, \infty)$ and $\eta(x)/x \to 0$:
   - `Papers.arxiv_2403_14901.exists_concave_envelope_of_planar_ray_recession` (`Papers/arxiv_2403_14901/Recession.lean`):
     proves this sharp planar reduction (`x₁ > 0`).
   - `Papers.arxiv_2403_14901.inCalG_of_ray_subset_planarEtaDomain` (`Papers/arxiv_2403_14901/PlanarCase.lean`):
     constructs the Proposition 4.4 counterexample on `planarEtaDomain η` and tests its
     modulus along the half-ray $[x_1, \infty) \times \{0\}$, establishing `H + b ∈ 𝒢_2(ω)` and thus
     the full Theorem 5.5.

---

### Formalization Note (Minor Typographical Slip in Proof of Lemma 5.2 (ii))

In `main.tex` (`arXiv:2403.14901v1`), line 808 (Section 5, proof of
Lemma 5.2 (ii)), the displayed intermediate inequality reads
$$0 \le \lim_{h\to\infty}\frac{\omega(h)}{h} = \omega(1)\lim_{h\to\infty}\frac{n\omega(h)}{\frac{h}{n}\omega(1)} \le \liminf_{h\to\infty}\frac{n\omega(h)}{\omega\bigl(\frac{h}{n}\bigr)},$$
where $n$ appears in the numerator instead of the denominator on the left-hand side and the factor
$\omega(1)$ is omitted on the right-hand side. The statement of Lemma 5.2 (ii)
($\lim_{h\to\infty}\omega(h)/h = 0$) is completely valid and follows from the concave ratio bound
$\omega(h/n) \le (h/n)\omega(1)$ for $h \ge n$, which yields
$$\frac{\omega(h)}{h} \le \omega(1) \cdot \frac{\omega(h)}{n\,\omega(h/n)}$$
(`Papers.arxiv_2403_14901.tendsto_div_atTop_zero_of_hasConditionStar` in `Papers/arxiv_2403_14901/ModulusCondition.lean`).

## Source & Attribution

- **Title**: Functions on a convex set which are both $\omega$-semiconvex and $\omega$-semiconcave II
- **Author**: Václav Kryštof
- **Copyright**: Copyright © 2024 Václav Kryštof (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: <https://arxiv.org/abs/2403.14901v1> (`arXiv:2403.14901v1`, math.CA, 2024-03-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and these Lean 4 formalization files are provided
  without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`.lean` modules, `README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating the mathematical definitions, statements,
  and proofs from the source preprint into Lean 4. No endorsement by or affiliation with the original
  author is implied.

## Scope

- **Root umbrella**: [`Papers/arxiv-2403.14901.lean`](Papers/arxiv_2403_14901/)
  (`module Papers.arxiv_2403_14901`, namespace `Papers.arxiv_2403_14901`).
- **Scope**: Formalizes all main theorems, propositions, lemmas, definitions, and remarks from
  Sections 1–5 of `arXiv:2403.14901v1` in Euclidean spaces `EuclideanSpace ℝ (Fin n)` with `0` `sorry`s,
  together with concrete Case (a) and Case (b) domain witnesses (`parabolicHalfDomain`,
  `slabDomain3D`) and a formal counterexample and repair for a minor proof-step discrepancy in
  Section 5 Case (a) (documented in `## Formalization Notes`).

## Module Architecture & Dependency DAG

```
Defs (moduli, IsOmegaSemiconvexOn, IsOmegaSemiconcaveOn, MemC1Modulus, InCalG, Stechkin)
  ├──▶ Semiconvex (continuity, C¹, le_lines TFAE, strip_inCalG, inCalG_of_linear_surj)
  ├──▶ ModulusEta (omegaEtaSum, omegaEta, subadditivity, concave lower bound, increment bounds)
  │      ├──▶ Envelope (omegaEtaEnvelope, concavity, step bound, uniform increment estimate)
  │      │      └──▶ PlanarCase (planarEtaDomain, le_g1, pr_main, Case (a) ray transfer)
  │      └──▶ ModulusCondition (HasConditionStar, rpow/log examples & non-examples, le_condition)
  └──▶ Recession (le_rec, Rockafellar le_rock, le_projection, Case (a)/(b) planar reductions)
         └──▶ MainTheorem (th_main, th_1, co_1, parabolicHalfDomain, slabDomain3D)
```

| File | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_2403_14901/Defs.lean) | 788 | `IsModulus`, `IsSubadditiveOnIci`, `UniformContinuousWithModulusOn`, `MemC1Modulus`, `MemC1Alpha`, `IsOmegaSemiconvexOn`, `IsOmegaSemiconcaveOn`, `IsPosCone`, `ContainsTranslatedCone`, `InCalG`, nonnegative concave functions, Stechkin's lemma |
| [`Semiconvex.lean`](Papers/arxiv_2403_14901/Semiconvex.lean) | 1377 | Continuity and `C¹` regularity (`re_continuous`), `re_gn` (i), `le_lines` TFAE, `[KZ, Lemma 2.3]` derivative-increment criterion, `strip_inCalG` (`le_kz1`), `inCalG_of_linear_surj` (`le_kz2`) |
| [`Recession.lean`](Papers/arxiv_2403_14901/Recession.lean) | 1443 | Recession cones (`le_rec`), Rockafellar's linear-image theorem (`le_rock`), inductive projection to `ℝ²` (`le_projection`), planar half-ray and strip reductions |
| [`ModulusEta.lean`](Papers/arxiv_2403_14901/ModulusEta.lean) | 715 | Partition sums `omegaEtaSum`, auxiliary modulus `omegaEta` (`de_omegaeta`), trivial bound (`re_trivial`), modulus & subadditivity (`le_modulus`), concave lower bound (`le_lowerestimate`), increment lemmas (`le_est`, `le_est2`) |
| [`Envelope.lean`](Papers/arxiv_2403_14901/Envelope.lean) | 750 | Upper concave envelope `omegaEtaEnvelope` (`le_envelope`), concavity and `η`-step bound, uniform increment estimate `concave_increment_le_of_step_and_origin` (`le_g2`) |
| [`PlanarCase.lean`](Papers/arxiv_2403_14901/PlanarCase.lean) | 1207 | `planarEtaDomain`, Lemma 4.1 (`le_g1`), Proposition 4.4 (`pr_main`), and Case (a) ray transfer `inCalG_of_ray_subset_planarEtaDomain` |
| [`ModulusCondition.lean`](Papers/arxiv_2403_14901/ModulusCondition.lean) | 855 | Condition `(*)` (`HasConditionStar`), power/logarithmic examples and non-examples (`eq_condition`, `re_condition`), and consequences (`le_condition`) |
| [`MainTheorem.lean`](Papers/arxiv_2403_14901/MainTheorem.lean) | 723 | Main theorem (`th_main`), power theorem (`th_1`), line-derivative/Taylor corollaries (`co_1`), `parabolicHalfDomain`, Case (a) full-ray counterexample, and `slabDomain3D` |
| [`../arxiv-2403.14901.lean`](Papers/arxiv_2403_14901/) | — | Pure-import umbrella re-exporting all eight modules |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`, `arXiv:2403.14901v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| **Theorem 1.1 (lines 73–75)** | `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Alpha` | `MainTheorem` |
| **Corollary 1.2 (lines 84–91)** | `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Alpha` | `MainTheorem` |
| General `ω` reformulation (Section 1, line 93) | `Papers.arxiv_2403_14901.exists_lineDeriv_taylor_not_memC1Modulus` | `MainTheorem` |
| Definitions 2.1, 2.2 (`$C^{1,\omega}$`, `$C^{1,\alpha}$`), and 2.3 (lines 99–120) | `Papers.arxiv_2403_14901.IsModulus`, `Papers.arxiv_2403_14901.UniformContinuousWithModulusOn`, `Papers.arxiv_2403_14901.MemC1Modulus`, `Papers.arxiv_2403_14901.MemC1Alpha`, `Papers.arxiv_2403_14901.IsOmegaSemiconvexOn`, `Papers.arxiv_2403_14901.IsOmegaSemiconcaveOn` | `Defs` |
| Remark 2.4 (lines 123–129) | `Papers.arxiv_2403_14901.continuousOn_of_isOmegaSemiconvexOn`, `Papers.arxiv_2403_14901.continuousOn_of_isOmegaSemiconcaveOn`, `Papers.arxiv_2403_14901.contDiffOn_one_of_isOmegaSemiconvexOn_and_isOmegaSemiconcaveOn` | `Semiconvex` |
| **Lemma 2.5 (lines 133–147)** | `Papers.arxiv_2403_14901.hasFDerivAt_and_taylor_of_isOmegaSemiconvex_semiconcave`, `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_of_taylor`, `Papers.arxiv_2403_14901.lineDeriv_uniformContinuousWithModulusOn_of_taylor`, `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_of_lineDeriv`, `Papers.arxiv_2403_14901.tfae_isOmegaSemiconvex_lineDeriv_taylor` | `Semiconvex` |
| Remarks 2.6–2.7 (lines 150–170) | `Papers.arxiv_2403_14901.IsSubadditiveOnIci`, `Papers.arxiv_2403_14901.IsModulus.subadditive_of_concaveOn`, `Papers.arxiv_2403_14901.IsModulus.exists_concave_between_of_subadditive`, `Papers.arxiv_2403_14901.concaveOn_Ioi_monotoneOn`, `Papers.arxiv_2403_14901.concaveOn_Ioi_div_antitoneOn`, `Papers.arxiv_2403_14901.concaveOn_Ioi_mul_le`, `Papers.arxiv_2403_14901.concaveOn_Ici_monotoneOn`, `Papers.arxiv_2403_14901.concaveOn_Ici_div_antitoneOn`, `Papers.arxiv_2403_14901.concaveOn_Ici_mul_le` | `Defs` |
| Definition 2.8 & Remark 2.9 (lines 176–188) | `Papers.arxiv_2403_14901.InCalG`, `Papers.arxiv_2403_14901.inCalG_iff_without_contDiff`, `Papers.arxiv_2403_14901.InCalG.not_memC1Modulus`, `Papers.arxiv_2403_14901.InCalG.of_add_image` | `Defs`, `Semiconvex` |
| **Lemma 2.10 (lines 193–199)** | `Papers.arxiv_2403_14901.strip_inCalG` | `Semiconvex` |
| **Lemma 2.12 (lines 212–221)** | `Papers.arxiv_2403_14901.recessionCone_eq_recessionCone_closure`, `Papers.arxiv_2403_14901.isClosed_recessionCone_of_isOpen_convex`, `Papers.arxiv_2403_14901.mem_recessionCone_iff_exists_ray`, `Papers.arxiv_2403_14901.one_le_finrank_span_recessionCone`, `Papers.arxiv_2403_14901.finrank_span_recessionCone_eq_iff` | `Recession` |
| **Lemma 2.13 (lines 225–227)** | `Papers.arxiv_2403_14901.inCalG_of_linear_surj` | `Semiconvex` |
| **Lemma 2.14 (lines 233–243)** | `Papers.arxiv_2403_14901.isClosed_image_and_recessionCone_of_isClosed_convex`, `Papers.arxiv_2403_14901.recessionCone_linear_image_eq` | `Recession` |
| Definition 3.1 (Equation (3)) & Remark 3.3 (lines 251–282) | `Papers.arxiv_2403_14901.omegaEtaSum`, `Papers.arxiv_2403_14901.omegaEta`, `Papers.arxiv_2403_14901.omegaEta_le_trivial` | `ModulusEta` |
| **Lemma 3.4 (lines 284–330)** | `Papers.arxiv_2403_14901.isModulus_omegaEta`, `Papers.arxiv_2403_14901.omegaEta_add_le`, `Papers.arxiv_2403_14901.isSubadditiveOnIci_omegaEta` | `ModulusEta` |
| **Lemma 3.5 (lines 336–372)** | `Papers.arxiv_2403_14901.mul_div_le_omegaEta` | `ModulusEta` |
| **Lemmas 3.6–3.7 (lines 374–421)** | `Papers.arxiv_2403_14901.omegaEta_add_le_add_max`, `Papers.arxiv_2403_14901.omegaEta_add_le_add_two_mul` | `ModulusEta` |
| **Lemma 4.1 (lines 427–481)** | `Papers.arxiv_2403_14901.planarEtaDomain`, `Papers.arxiv_2403_14901.isOpen_planarEtaDomain`, `Papers.arxiv_2403_14901.convex_planarEtaDomain`, `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_mul_snd` | `PlanarCase` |
| **Lemma 4.2 (lines 483–549)** | `Papers.arxiv_2403_14901.omegaEtaEnvelope`, `Papers.arxiv_2403_14901.concaveOn_omegaEtaEnvelope`, `Papers.arxiv_2403_14901.isModulus_omegaEtaEnvelope`, `Papers.arxiv_2403_14901.omegaEta_le_omegaEtaEnvelope`, `Papers.arxiv_2403_14901.omegaEtaEnvelope_le_two_mul`, `Papers.arxiv_2403_14901.omegaEtaEnvelope_add_eta_le` | `Envelope` |
| **Lemma 4.3 (lines 553–590)** | `Papers.arxiv_2403_14901.concave_increment_le_of_step_and_origin`, `Papers.arxiv_2403_14901.omegaEtaEnvelope_sub_le` | `Envelope` |
| **Proposition 4.4 (lines 594–756)** | `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_planarEtaDomain` | `PlanarCase` |
| Condition `(*)`, Equation (31), and Remark 5.1 (lines 760–785) | `Papers.arxiv_2403_14901.HasConditionStar`, `Papers.arxiv_2403_14901.hasConditionStar_rpow`, `Papers.arxiv_2403_14901.exists_concave_modulus_rpow_mul_log_rpow_hasConditionStar`, `Papers.arxiv_2403_14901.not_hasConditionStar_id`, `Papers.arxiv_2403_14901.exists_concave_modulus_div_log_rpow_not_hasConditionStar` | `ModulusCondition` |
| **Lemma 5.2 (lines 791–825)** | `Papers.arxiv_2403_14901.pos_of_hasConditionStar`, `Papers.arxiv_2403_14901.liminf_div_pos_of_hasConditionStar`, `Papers.arxiv_2403_14901.tendsto_div_atTop_zero_of_hasConditionStar`, `Papers.arxiv_2403_14901.liminf_div_omegaEta_eq_zero_of_hasConditionStar`, `Papers.arxiv_2403_14901.liminf_real_div_omegaEta_eq_zero_of_hasConditionStar` | `ModulusCondition` |
| **Lemma 5.3 (lines 830–877)** | `Papers.arxiv_2403_14901.exists_linear_surj_recessionCone_eq` | `Recession` |
| **Theorem 5.5 (lines 886–912)** | `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_not_memC1Modulus`, `Papers.arxiv_2403_14901.exists_concave_envelope_of_planar_ray_recession`, `Papers.arxiv_2403_14901.exists_linearEquiv_strip_of_planar_line_recession`, `Papers.arxiv_2403_14901.inCalG_of_ray_subset_planarEtaDomain` | `Recession`, `PlanarCase`, `MainTheorem` |
| Intended-domain witnesses & Case (a) shift counterexample | `Papers.arxiv_2403_14901.parabolicHalfDomain_satisfies_main_hypotheses`, `Papers.arxiv_2403_14901.no_full_ray_shift_of_parabolic_half_domain`, `Papers.arxiv_2403_14901.slabDomain3D_satisfies_main_hypotheses` | `MainTheorem` |

## Verification Commands

Run from repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_14901'
lake exe axioms --module 'Papers.arxiv_2403_14901'
```
