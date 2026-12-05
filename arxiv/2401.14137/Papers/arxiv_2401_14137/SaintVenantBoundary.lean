module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Ferdinand Thein, "On the
   relation between approaches for boundary feedback control of hyperbolic systems",
   arXiv:2401.14137, https://arxiv.org/abs/2401.14137, DOI:
   https://doi.org/10.1016/j.ejcon.2025.101182. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14137.SaintVenant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saint-Venant Boundary Split, Boundary Flux Integrals, and Feedback Control Laws

Formalizes the boundary analysis in Section 5.1 (`\label{sec:ex_saintvenant}`, lines 562–617)
and Appendix B (`\label{app:bound_contr}`, lines 1006–1273) of Herty and Thein
(arXiv:2401.14137) on the rectangular channel $\Omega = [0, L] \times [0, 1]$:
1. Exponential (`svWeightHT`) and linear (`svWeightYY`) Lyapunov weights (`\eqref{def:weight_fun}`),
   convexity comparison $\delta_{\mathrm{HT}}(x) \ge \delta_{\mathrm{YY}}(x)$, and equality with
   $\exp(\mu(\mathbf{x}))$ for `sscLinearPotential ![-1, 0] (2 * L)`.
2. Characteristic sign split (`\eqref{bound_split}`): $\Gamma_1^- = \partial\Omega$,
   $\Gamma_2^- = \{0\} \times (0, 1)$, and $\Gamma_3^- = \emptyset$ in the subcritical regime
   $0 < w^* < \sqrt{gH^*}$.
3. Explicit characteristic transforms (`\eqref{sv_vec_trafo}`), the four boundary flux integrals
   $BC^{(I)}, \dots, BC^{(IV)}$ (`\eqref{boundary_part_1}`–`\eqref{boundary_part_4}`), their
   identification with `TauCeti.boxBoundarySum ![0, 0] ![L, 1]`, and individual bounds under
   inflow, outflow, and solid-wall conditions.
4. Spillway affine change of variables $x = \frac{L}{3}(y + 1)$ on $[L/3, 2L/3]$ and coupled
   boundary flux nonnegativity $\mathcal{BC} \ge 0$ (`\eqref{contr_b:boundary_part_1}`–
   `\eqref{control_conditions}`).
5. The five boundary feedback laws in characteristic and primitive variables
   (`\eqref{contr_a_charvar_bp1}`–`\eqref{contr_primvar_bp4}`), the Yang–Yong (2024) gain
   identification $(k_1, k_2, k_3, k_4) = (\sqrt{\beta}, \sqrt{\alpha}, \sqrt{\varepsilon},
   \sqrt{\gamma/2})$, and closed-loop exponential $L^2$ decay on $[0, L] \times [0, 1]$.

## Main declarations

- `Papers.«arxiv-2401.14137».svWeightHT`, `Papers.«arxiv-2401.14137».svWeightYY`,
  `Papers.«arxiv-2401.14137».svWeightHT_ge_svWeightYY`: Lyapunov boundary weights.
- `Papers.«arxiv-2401.14137».svRectBoundary`, `Papers.«arxiv-2401.14137».svOutwardNormal`,
  `Papers.«arxiv-2401.14137».svBoundary_split`: controllable and uncontrollable boundary parts.
- `Papers.«arxiv-2401.14137».svBC1`, `Papers.«arxiv-2401.14137».svBC2`,
  `Papers.«arxiv-2401.14137».svBC3`, `Papers.«arxiv-2401.14137».svBC4`,
  `Papers.«arxiv-2401.14137».svBoundarySum_eq_boxBoundarySum`: Parts I–IV boundary integrals and
  box divergence flux identity.
- `Papers.«arxiv-2401.14137».svSpillway_change_of_variables`,
  `Papers.«arxiv-2401.14137».svBoundarySum_nonneg_weightHT`,
  `Papers.«arxiv-2401.14137».svBoundarySum_nonneg_weightYY`: spillway coupling and nonnegativity.
- `Papers.«arxiv-2401.14137».svControl_left_char_iff_prim`,
  `Papers.«arxiv-2401.14137».svControl_spillway_char_iff_prim`,
  `Papers.«arxiv-2401.14137».svControl_left_transverse_prim`,
  `Papers.«arxiv-2401.14137».svControl_right_char_iff_prim`,
  `Papers.«arxiv-2401.14137».svYangYong_gain_identities`,
  `Papers.«arxiv-2401.14137».sv_exp_decay_rect_box`: feedback control equivalences and decay.

## Source correspondence

- `main.tex` (Section 5.1, lines 562–617; Appendix B
  `\label{app:bound_contr}`, lines 1006–1273).

## Formalization notes

None (note: line 1264 of `main.tex` contains a typographical label $v(t,L,y)=0$ for the
Part IV top-boundary condition $v(t,x,1)=0$ already stated accurately in line 1116).
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix MeasureTheory Set

section Weights

/-- Exponential Lyapunov weight $\delta_{\mathrm{HT}}(x) = \exp(\ln(2L) - x/(2L))$
(`\eqref{def:weight_fun}`, line 581). -/
noncomputable def svWeightHT (L x : ℝ) : ℝ :=
  Real.exp (Real.log (2 * L) - x / (2 * L))

theorem svWeightHT_def (L x : ℝ) :
    svWeightHT L x = Real.exp (Real.log (2 * L) - x / (2 * L)) := by rw [svWeightHT]

@[simp] theorem svWeightHT_apply (L x : ℝ) :
    svWeightHT L x = Real.exp (Real.log (2 * L) - x / (2 * L)) := by rw [svWeightHT_def]

/-- Linear Yang–Yong Lyapunov weight $\delta_{\mathrm{YY}}(x) = 2L - x$
(`\eqref{def:weight_fun}`, line 582). -/
def svWeightYY (L x : ℝ) : ℝ := 2 * L - x

theorem svWeightYY_def (L x : ℝ) : svWeightYY L x = 2 * L - x := by rw [svWeightYY]

@[simp] theorem svWeightYY_apply (L x : ℝ) : svWeightYY L x = 2 * L - x := by rw [svWeightYY_def]

/-- Connection between `svWeightHT` and the linear SSC potential `sscLinearPotential` with
gradient $\alpha = (-1, 0)$ and scaling $K = 2L$. -/
theorem svWeightHT_eq_exp_sscLinearPotential (L : ℝ) (x : Fin 2 → ℝ) :
    svWeightHT L (x 0) = Real.exp (sscLinearPotential ![-1, 0] (2 * L) x) := by
  rw [svWeightHT_apply, sscLinearPotential_def, Fin.sum_univ_two]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Connection between `svWeightYY` and the linear weight $K + \sum_{k=1}^2 \alpha_k x_k$
for $\alpha = (-1, 0)$ and $K = 2L$. -/
theorem svWeightYY_eq_linear_weight (L : ℝ) (x : Fin 2 → ℝ) :
    svWeightYY L (x 0) = 2 * L + ∑ k : Fin 2, ![-1, 0] k * x k := by
  rw [svWeightYY_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem svWeightHT_zero {L : ℝ} (hL : 0 < L) : svWeightHT L 0 = 2 * L := by
  rw [svWeightHT_apply, zero_div, sub_zero, Real.exp_log (by positivity)]

theorem svWeightHT_pos (L x : ℝ) : 0 < svWeightHT L x := Real.exp_pos _

theorem svWeightYY_pos_on_Icc {L x : ℝ} (hL : 0 < L) (hx : x ≤ L) : 0 < svWeightYY L x := by
  rw [svWeightYY_apply]; linarith

/-- Convexity lower bound $\delta_{\mathrm{HT}}(x) \ge \delta_{\mathrm{YY}}(x) = 2L - x$ for all
$x \in \mathbb{R}$ when $L > 0$. -/
theorem svWeightHT_ge_svWeightYY {L : ℝ} (hL : 0 < L) (x : ℝ) :
    svWeightYY L x ≤ svWeightHT L x := by
  have hlin := exp_potential_ge_linear_weight (by positivity : 0 < 2 * L) ![-1, 0] ![x, 0]
  rw [← svWeightHT_eq_exp_sscLinearPotential, ← svWeightYY_eq_linear_weight] at hlin
  exact hlin

end Weights

section BoundarySplit

/-- Rectangular channel boundary
$\partial\Omega = [0, L] \times \{0\} \cup \{L\} \times [0, 1] \cup [0, L] \times \{1\} \cup
\{0\} \times [0, 1]$ (line 564). -/
def svRectBoundary (L : ℝ) : Set (Fin 2 → ℝ) :=
  {x | (x 0 = 0 ∧ x 1 ∈ Icc 0 1) ∨ (x 0 ∈ Icc 0 L ∧ x 1 = 0) ∨
       (x 0 = L ∧ x 1 ∈ Icc 0 1) ∨ (x 0 ∈ Icc 0 L ∧ x 1 = 1)}

/-- Outward unit normal $\mathbf{n}(\mathbf{x})$ along the four sides of $[0, L] \times [0, 1]$
(with horizontal normals at the corners so $\Gamma_2^- = \{0\} \times (0, 1)$ matches
`\eqref{bound_split}`). -/
noncomputable def svOutwardNormal (L : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ := by
  classical
  exact if x 0 = 0 ∧ x 1 ∈ Ioo 0 1 then ![-1, 0]
    else if x 0 = L ∧ x 1 ∈ Ioo 0 1 then ![1, 0]
    else if x 1 = 0 then ![0, -1]
    else ![0, 1]

/-- Characteristic eigenvalue signs on each of the four sides of $[0, L] \times [0, 1]$ in the
subcritical regime $0 < w^* < \sqrt{gH^*}$. -/
theorem svBoundary_characteristic_signs {wStar g HStar : ℝ}
    (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) :
    (svEigenvalues wStar g HStar (-1) 0 < 0 ∧
      svEigenvalues wStar g HStar (-1) 1 < 0 ∧
      0 < svEigenvalues wStar g HStar (-1) 2) ∧
    (svEigenvalues wStar g HStar 0 0 < 0 ∧
      svEigenvalues wStar g HStar 0 1 = 0 ∧
      0 < svEigenvalues wStar g HStar 0 2) ∧
    (svEigenvalues wStar g HStar 1 0 < 0 ∧
      0 < svEigenvalues wStar g HStar 1 1 ∧
      0 < svEigenvalues wStar g HStar 1 2) := by
  simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by ring, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

/-- Controllable and uncontrollable boundary decomposition (`\eqref{bound_split}`, lines 600–602):
$\Gamma_1^- = \partial\Omega$, $\Gamma_1^+ = \emptyset$, $\Gamma_2^- = \{0\} \times (0, 1)$,
$\Gamma_2^+ = \partial\Omega \setminus \Gamma_2^-$, $\Gamma_3^- = \emptyset$, and
$\Gamma_3^+ = \partial\Omega$. -/
theorem svBoundary_split {wStar g HStar L : ℝ}
    (_hL : 0 < L) (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) :
    {x ∈ svRectBoundary L | svEigenvalues wStar g HStar (svOutwardNormal L x 0) 0 < 0} =
      svRectBoundary L ∧
    {x ∈ svRectBoundary L | 0 ≤ svEigenvalues wStar g HStar (svOutwardNormal L x 0) 0} = ∅ ∧
    {x ∈ svRectBoundary L | svEigenvalues wStar g HStar (svOutwardNormal L x 0) 1 < 0} =
      {x | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} ∧
    {x ∈ svRectBoundary L | 0 ≤ svEigenvalues wStar g HStar (svOutwardNormal L x 0) 1} =
      svRectBoundary L \ {x | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} ∧
    {x ∈ svRectBoundary L | svEigenvalues wStar g HStar (svOutwardNormal L x 0) 2 < 0} = ∅ ∧
    {x ∈ svRectBoundary L | 0 ≤ svEigenvalues wStar g HStar (svOutwardNormal L x 0) 2} =
      svRectBoundary L := by
  have hn1 : ∀ x, svOutwardNormal L x 0 = -1 ↔ x 0 = 0 ∧ x 1 ∈ Ioo 0 1 := by
    intro x
    unfold svOutwardNormal
    split_ifs with h1 h2 h3
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
  have hn_vals : ∀ x,
      svOutwardNormal L x 0 = -1 ∨ svOutwardNormal L x 0 = 1 ∨ svOutwardNormal L x 0 = 0 := by
    intro x
    unfold svOutwardNormal
    split_ifs <;> simp
  have h1_lt : ∀ x, svEigenvalues wStar g HStar (svOutwardNormal L x 0) 0 < 0 := by
    intro x
    rcases hn_vals x with h | h | h <;> rw [h, svEigenvalues_zero] <;> linarith
  have h3_pos : ∀ x, 0 < svEigenvalues wStar g HStar (svOutwardNormal L x 0) 2 := by
    intro x
    rcases hn_vals x with h | h | h <;> rw [h, svEigenvalues_two] <;> linarith
  have h2_lt_iff : ∀ x,
      svEigenvalues wStar g HStar (svOutwardNormal L x 0) 1 < 0 ↔ x 0 = 0 ∧ x 1 ∈ Ioo 0 1 := by
    intro x
    rw [svEigenvalues_one, ← hn1]
    rcases hn_vals x with h | h | h <;> rw [h] <;> constructor <;> intro hyp <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro _; exact h1_lt x
  · ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _; exact h1_lt x
  · ext x
    simp only [mem_ofPred_eq, h2_lt_iff, and_iff_right_iff_imp]
    rintro ⟨hx0, hx1⟩
    exact Or.inl ⟨hx0, Ioo_subset_Icc_self hx1⟩
  · ext x
    simp only [mem_sdiff, mem_ofPred_eq, ← not_lt, h2_lt_iff]
  · ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _; exact le_of_lt (h3_pos x)
  · ext x
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro _; exact le_of_lt (h3_pos x)

end BoundarySplit

section BoundaryIntegrals

/-- Explicit characteristic vector on Part I ($\{0\} \times [0, 1]$, $\nu = (-1, 0)$, line 1012):
$\mathbf{v} = \frac{1}{\sqrt{2}}(\tilde{h} + w, -\sqrt{2}v, \tilde{h} - w)^T$. -/
theorem svCharToPrim_part1 (w : Fin 3 → ℝ) :
    svCharToPrim (-1) 0 w =
      ![(Real.sqrt 2)⁻¹ * (w 0 + w 1), -w 2, (Real.sqrt 2)⁻¹ * (w 0 - w 1)] := by
  rw [svCharToPrim_apply]
  ext i; fin_cases i; all_goals simp [sub_eq_add_neg]

/-- Explicit characteristic vector on Part II ($[0, L] \times \{0\}$, $\nu = (0, -1)$, line 1043):
$\mathbf{v} = \frac{1}{\sqrt{2}}(\tilde{h} + v, \sqrt{2}w, \tilde{h} - v)^T$. -/
theorem svCharToPrim_part2 (w : Fin 3 → ℝ) :
    svCharToPrim 0 (-1) w =
      ![(Real.sqrt 2)⁻¹ * (w 0 + w 2), w 1, (Real.sqrt 2)⁻¹ * (w 0 - w 2)] := by
  rw [svCharToPrim_apply]
  ext i; fin_cases i; all_goals simp [sub_eq_add_neg]

/-- Explicit characteristic vector on Part III ($\{L\} \times [0, 1]$, $\nu = (1, 0)$, line 1073):
$\mathbf{v} = \frac{1}{\sqrt{2}}(\tilde{h} - w, \sqrt{2}v, \tilde{h} + w)^T$. -/
theorem svCharToPrim_part3 (w : Fin 3 → ℝ) :
    svCharToPrim 1 0 w =
      ![(Real.sqrt 2)⁻¹ * (w 0 - w 1), w 2, (Real.sqrt 2)⁻¹ * (w 0 + w 1)] := by
  rw [svCharToPrim_apply]
  ext i; fin_cases i; all_goals simp

/-- Explicit characteristic vector on Part IV ($[0, L] \times \{1\}$, $\nu = (0, 1)$, line 1102):
$\mathbf{v} = \frac{1}{\sqrt{2}}(\tilde{h} - v, -\sqrt{2}w, \tilde{h} + v)^T$. -/
theorem svCharToPrim_part4 (w : Fin 3 → ℝ) :
    svCharToPrim 0 1 w =
      ![(Real.sqrt 2)⁻¹ * (w 0 - w 2), -w 1, (Real.sqrt 2)⁻¹ * (w 0 + w 2)] := by
  rw [svCharToPrim_apply]
  ext i; fin_cases i; all_goals simp

/-- Boundary integral $BC^{(I)}$ on $\{0\} \times [0, 1]$ (`\eqref{boundary_part_1}`, line 1018). -/
noncomputable def svBC1 (wStar g HStar : ℝ) (δ : (Fin 2 → ℝ) → ℝ)
    (u : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ((-wStar - Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 -
      wStar * (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 +
      (-wStar + Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) *
      δ ![0, y]

/-- Boundary integral $BC^{(II)}$ on $[0, L] \times \{0\}$ (`\eqref{boundary_part_2}`,
line 1049). -/
noncomputable def svBC2 (g HStar L : ℝ) (δ : (Fin 2 → ℝ) → ℝ)
    (u : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
      Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
      δ ![x, 0]

/-- Boundary integral $BC^{(III)}$ on $\{L\} \times [0, 1]$ (`\eqref{boundary_part_3}`,
line 1079). -/
noncomputable def svBC3 (wStar g HStar L : ℝ) (δ : (Fin 2 → ℝ) → ℝ)
    (u : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    ((wStar - Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 +
      wStar * (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 +
      (wStar + Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) *
      δ ![L, y]

/-- Boundary integral $BC^{(IV)}$ on $[0, L] \times \{1\}$ (`\eqref{boundary_part_4}`,
line 1108). -/
noncomputable def svBC4 (g HStar L : ℝ) (δ : (Fin 2 → ℝ) → ℝ)
    (u : (Fin 2 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L,
    ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 1 (u ![x, 1]) 0) ^ 2 +
      Real.sqrt (g * HStar) * (svCharToPrim 0 1 (u ![x, 1]) 2) ^ 2) *
      δ ![x, 1]

private lemma integral_Icc_fin1_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), f (x 0)) = ∫ t in a..b, f t := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hpre :
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b =
        Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
    ext x
    simp only [MeasurableEquiv.funUnique_apply, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_one]
    rfl
  have heq :
      (∫ x in Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), f (x 0)) =
        ∫ t in Icc a b, f t := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) f (Icc a b)]
    rfl
  rw [heq, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Equivalence between `svBC1 + svBC2 + svBC3 + svBC4` and the 2D box divergence boundary flux
`TauCeti.boxBoundarySum ![0, 0] ![L, 1]` for `energyFlux` with weight $\delta(\mathbf{x}) =
\exp(\mu(\mathbf{x}))$. -/
theorem svBoundarySum_eq_boxBoundarySum {wStar g HStar L : ℝ} (hL : 0 ≤ L)
    (μ : (Fin 2 → ℝ) → ℝ) (u : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    svBC1 wStar g HStar (fun x ↦ Real.exp (μ x)) u +
      svBC2 g HStar L (fun x ↦ Real.exp (μ x)) u +
      svBC3 wStar g HStar L (fun x ↦ Real.exp (μ x)) u +
      svBC4 g HStar L (fun x ↦ Real.exp (μ x)) u =
    TauCeti.boxBoundarySum ![0, 0] ![L, 1]
      (energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u) := by
  rw [TauCeti.boxBoundarySum_def, Fin.sum_univ_two]
  have hi0_hi :
      ((![L, 1] : Fin 2 → ℝ) ∘ (0 : Fin 2).succAbove) = fun _ : Fin 1 ↦ 1 := by
    ext j; fin_cases j; rfl
  have hi0_lo :
      ((![0, 0] : Fin 2 → ℝ) ∘ (0 : Fin 2).succAbove) = fun _ : Fin 1 ↦ 0 := by
    ext j; fin_cases j; rfl
  have hi1_hi :
      ((![L, 1] : Fin 2 → ℝ) ∘ (1 : Fin 2).succAbove) = fun _ : Fin 1 ↦ L := by
    ext j; fin_cases j; rfl
  have hi1_lo :
      ((![0, 0] : Fin 2 → ℝ) ∘ (1 : Fin 2).succAbove) = fun _ : Fin 1 ↦ 0 := by
    ext j; fin_cases j; rfl
  have hins0_L : ∀ x : Fin 1 → ℝ, (0 : Fin 2).insertNth L x = ![L, x 0] := by
    intro x; ext j; fin_cases j <;> rfl
  have hins0_0 : ∀ x : Fin 1 → ℝ, (0 : Fin 2).insertNth 0 x = ![0, x 0] := by
    intro x; ext j; fin_cases j <;> rfl
  have hins1_1 : ∀ x : Fin 1 → ℝ, (1 : Fin 2).insertNth 1 x = ![x 0, 1] := by
    intro x; ext j; fin_cases j <;> rfl
  have hins1_0 : ∀ x : Fin 1 → ℝ, (1 : Fin 2).insertNth 0 x = ![x 0, 0] := by
    intro x; ext j; fin_cases j <;> rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hi0_hi, hi0_lo, hi1_hi, hi1_lo, hins0_L, hins0_0, hins1_1, hins1_0]
  rw [integral_Icc_fin1_eq_interval zero_le_one
      (fun y ↦ energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 0 ![L, y]),
    integral_Icc_fin1_eq_interval zero_le_one
      (fun y ↦ energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 0 ![0, y]),
    integral_Icc_fin1_eq_interval hL
      (fun x ↦ energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 1 ![x, 1]),
    integral_Icc_fin1_eq_interval hL
      (fun x ↦ energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 1 ![x, 0])]
  have hbc3 :
      (∫ y in (0 : ℝ)..1,
        energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 0 ![L, y]) =
      svBC3 wStar g HStar L (fun x ↦ Real.exp (μ x)) u := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [energyFlux_def]
    have hp : svA1 wStar g HStar = svPencil wStar g HStar 1 0 := by
      rw [svPencil_def, one_smul, zero_smul, add_zero]
    simp only [Matrix.cons_val_zero, hp]
    rw [svPencil_quadForm_char (by norm_num : (1 : ℝ) ^ 2 + 0 ^ 2 = 1), Fin.sum_univ_three]
    simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
    ring
  have hbc1 :
      -(∫ y in (0 : ℝ)..1,
        energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 0 ![0, y]) =
      svBC1 wStar g HStar (fun x ↦ Real.exp (μ x)) u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [energyFlux_def]
    have hp : -svA1 wStar g HStar = svPencil wStar g HStar (-1) 0 := by
      rw [svPencil_def, neg_one_smul, zero_smul, add_zero]
    simp only [Matrix.cons_val_zero]
    have hneg_q :
        -((u ![0, y] ⬝ᵥ (svA1 wStar g HStar *ᵥ u ![0, y])) * Real.exp (μ ![0, y])) =
          (u ![0, y] ⬝ᵥ ((-svA1 wStar g HStar) *ᵥ u ![0, y])) * Real.exp (μ ![0, y]) := by
      simp [neg_mulVec, dotProduct_neg]
    rw [hneg_q, hp, svPencil_quadForm_char (by norm_num : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1),
      Fin.sum_univ_three]
    simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
    ring
  have hbc4 :
      (∫ x in (0 : ℝ)..L,
        energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 1 ![x, 1]) =
      svBC4 g HStar L (fun x ↦ Real.exp (μ x)) u := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [energyFlux_def]
    have hp : svA2 g HStar = svPencil wStar g HStar 0 1 := by
      rw [svPencil_def, zero_smul, one_smul, zero_add]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, hp]
    rw [svPencil_quadForm_char (by norm_num : (0 : ℝ) ^ 2 + 1 ^ 2 = 1), Fin.sum_univ_three]
    simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
    ring
  have hbc2 :
      -(∫ x in (0 : ℝ)..L,
        energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar]) μ u 1 ![x, 0]) =
      svBC2 g HStar L (fun x ↦ Real.exp (μ x)) u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [energyFlux_def]
    have hp : -svA2 g HStar = svPencil wStar g HStar 0 (-1) := by
      rw [svPencil_def, zero_smul, neg_one_smul, zero_add]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hneg_q :
        -((u ![x, 0] ⬝ᵥ (svA2 g HStar *ᵥ u ![x, 0])) * Real.exp (μ ![x, 0])) =
          (u ![x, 0] ⬝ᵥ ((-svA2 g HStar) *ᵥ u ![x, 0])) * Real.exp (μ ![x, 0]) := by
      simp [neg_mulVec, dotProduct_neg]
    rw [hneg_q, hp, svPencil_quadForm_char (by norm_num : (0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 1),
      Fin.sum_univ_three]
    simp only [svEigenvalues_zero, svEigenvalues_one, svEigenvalues_two]
    ring
  rw [sub_eq_add_neg, sub_eq_add_neg]
  simp only [hbc3, hbc1, hbc4, hbc2]
  ring

/-- Upper bound $(\sqrt{gH^*} - w^*)/(\sqrt{gH^*} + w^*) < 1$ for $0 < w^* < \sqrt{gH^*}$
(`\eqref{contr:boundary_part_1}`, line 1027). -/
theorem svAlpha_upper_lt_one {wStar g HStar : ℝ}
    (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) :
    (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- **Part I bound (`\eqref{reminder:boundary_part_1}`, line 1035):**
On $\{0\} \times [0, 1]$, under $v_1(0, y)^2 = \alpha v_3(0, y)^2$ with
$\alpha \le (\sqrt{gH^*} - w^*)/(\sqrt{gH^*} + w^*)$ and $\delta(0, y) \ge 0$,
$BC^{(I)} \ge -w^* \int_0^1 v_2(0, y)^2 \delta(0, y)\,dy$. -/
theorem svBC1_ge {wStar g HStar α : ℝ} {δ : (Fin 2 → ℝ) → ℝ}
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hw : 0 ≤ wStar) (hsub : wStar < Real.sqrt (g * HStar))
    (hα_le : α ≤ (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar))
    (hδ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ δ ![0, y])
    (hbc1 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 = α * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2)
    (hint_lhs : IntervalIntegrable
      (fun y ↦ -wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ ![0, y])) volume 0 1)
    (hint_rhs : IntervalIntegrable
      (fun y ↦
        ((-wStar - Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 -
          wStar * (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 +
          (-wStar + Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) *
          δ ![0, y]) volume 0 1) :
    -wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ ![0, y] ≤
      svBC1 wStar g HStar δ u := by
  have hsum_pos : 0 < Real.sqrt (g * HStar) + wStar := by linarith
  have hα_mul : α * (Real.sqrt (g * HStar) + wStar) ≤ Real.sqrt (g * HStar) - wStar :=
    (le_div_iff₀ hsum_pos).mp hα_le
  have hcoeff : 0 ≤ (-wStar - Real.sqrt (g * HStar)) * α + (-wStar + Real.sqrt (g * HStar)) := by
    linarith
  rw [svBC1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun y hy ↦ ?_
  rw [hbc1 y hy]
  have hfac :
      ((-wStar - Real.sqrt (g * HStar)) * (α * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) -
          wStar * (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 +
          (-wStar + Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) *
        δ ![0, y] =
      -wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ ![0, y]) +
        (((-wStar - Real.sqrt (g * HStar)) * α + (-wStar + Real.sqrt (g * HStar))) *
          (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) * δ ![0, y] := by ring
  rw [hfac]
  have hrem : 0 ≤ (((-wStar - Real.sqrt (g * HStar)) * α + (-wStar + Real.sqrt (g * HStar))) *
      (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) * δ ![0, y] :=
    mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (hδ y hy)
  linarith

/-- Solid-wall equivalence on the bottom boundary $[0, L] \times \{0\}$
(`\eqref{contr:boundary_part_2}`, line 1057): $v = 0 \iff \tilde{h} + v = \tilde{h} - v
\implies v_1^2 = v_3^2$. -/
theorem svSolidWall_bottom_iff (h w v : ℝ) :
    (v = 0 ↔ h + v = h - v) ∧
      (v = 0 → (svCharToPrim 0 (-1) ![h, w, v] 0) ^ 2 =
        (svCharToPrim 0 (-1) ![h, w, v] 2) ^ 2) := by
  refine ⟨⟨fun hv ↦ by simp [hv], fun heq ↦ by linarith⟩, fun hv ↦ ?_⟩
  simp [svCharToPrim_part2, hv]

/-- **Part II spillway reduction (`\eqref{reminder:boundary_part_2}`, line 1065):**
Under the solid-wall condition $v(x, 0) = 0$ for $x \in [0, L/3) \cup (2L/3, L]$,
$BC^{(II)} = \sqrt{gH^*} \int_{L/3}^{2L/3} (v_3(x, 0)^2 - v_1(x, 0)^2)\delta(x, 0)\,dx$. -/
theorem svBC2_eq_spillway {g HStar L : ℝ} (hL : 0 ≤ L) {δ : (Fin 2 → ℝ) → ℝ}
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hwall : ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, u ![x, 0] 2 = 0)
    (hint1 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ ![x, 0]) volume 0 (L / 3))
    (hint2 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ ![x, 0]) volume (L / 3) (2 * L / 3))
    (hint3 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ ![x, 0]) volume (2 * L / 3) L) :
    svBC2 g HStar L δ u =
      Real.sqrt (g * HStar) *
        ∫ x in (L / 3)..(2 * L / 3),
          ((svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2 -
            (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2) * δ ![x, 0] := by
  let f : ℝ → ℝ := fun x ↦
    ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
      Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) * δ ![x, 0]
  have hf_zero : ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, f x = 0 := by
    intro x hx
    have hv := hwall x hx
    have hsq : (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 =
        (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2 := by
      simp [svCharToPrim_part2, hv]
    simp only [f, hsq]; ring
  have hint1' : IntervalIntegrable f volume 0 (L / 3) := hint1
  have hint2' : IntervalIntegrable f volume (L / 3) (2 * L / 3) := hint2
  have hint3' : IntervalIntegrable f volume (2 * L / 3) L := hint3
  have hsplit : svBC2 g HStar L δ u =
      (∫ x in (0 : ℝ)..(L / 3), f x) + (∫ x in (L / 3)..(2 * L / 3), f x) +
        (∫ x in (2 * L / 3)..L, f x) := by
    calc
      svBC2 g HStar L δ u = ∫ x in (0 : ℝ)..L, f x := rfl
      _ = (∫ x in (0 : ℝ)..(2 * L / 3), f x) + (∫ x in (2 * L / 3)..L, f x) :=
          (intervalIntegral.integral_add_adjacent_intervals (hint1'.trans hint2') hint3').symm
      _ = (∫ x in (0 : ℝ)..(L / 3), f x) + (∫ x in (L / 3)..(2 * L / 3), f x) +
            (∫ x in (2 * L / 3)..L, f x) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint1' hint2']
  have hleft_zero : (∫ x in (0 : ℝ)..(L / 3), f x) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine integral_eq_zero_of_ae ?_
    have hdiff : Ioc (0 : ℝ) (L / 3) \ {L / 3} ⊆ Ico (0 : ℝ) (L / 3) := by
      rintro x ⟨⟨hx0, hxu⟩, hxne⟩
      exact ⟨hx0.le, lt_of_le_of_ne hxu hxne⟩
    have hae : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) (L / 3))), x ∉ ({L / 3} : Set ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hnull : volume ({L / 3} : Set ℝ) = 0 := measure_singleton _
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx _ using hx
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hxne hxmem
    exact hf_zero x (Or.inl (hdiff ⟨hxmem, hxne⟩))
  have hright_zero : (∫ x in (2 * L / 3)..L, f x) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hxmem
    exact hf_zero x (Or.inr hxmem)
  rw [hsplit, hleft_zero, hright_zero, zero_add, add_zero, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [f]; ring

/-- **Part III bound (line 1096):**
On $\{L\} \times [0, 1]$, under $v_1(L, y)^2 = \beta v_3(L, y)^2$ with
$\beta \le (\sqrt{gH^*} + w^*)/(\sqrt{gH^*} - w^*)$ and $\delta(L, y) \ge 0$,
$BC^{(III)} \ge w^* \int_0^1 v_2(L, y)^2 \delta(L, y)\,dy \ge 0$. -/
theorem svBC3_ge {wStar g HStar L β : ℝ} {δ : (Fin 2 → ℝ) → ℝ}
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hw : 0 ≤ wStar) (hsub : wStar < Real.sqrt (g * HStar))
    (hβ_le : β ≤ (Real.sqrt (g * HStar) + wStar) / (Real.sqrt (g * HStar) - wStar))
    (hδ : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ δ ![L, y])
    (hbc3 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 = β * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2)
    (hint_lhs : IntervalIntegrable
      (fun y ↦ wStar * ((svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ ![L, y])) volume 0 1)
    (hint_rhs : IntervalIntegrable
      (fun y ↦
        ((wStar - Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 +
          wStar * (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 +
          (wStar + Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) *
          δ ![L, y]) volume 0 1) :
    wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ ![L, y] ≤
        svBC3 wStar g HStar L δ u ∧
      0 ≤ svBC3 wStar g HStar L δ u := by
  have hdiff_pos : 0 < Real.sqrt (g * HStar) - wStar := by linarith
  have hβ_mul : β * (Real.sqrt (g * HStar) - wStar) ≤ Real.sqrt (g * HStar) + wStar :=
    (le_div_iff₀ hdiff_pos).mp hβ_le
  have hcoeff : 0 ≤ (wStar - Real.sqrt (g * HStar)) * β + (wStar + Real.sqrt (g * HStar)) := by
    linarith
  have hge :
      wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ ![L, y] ≤
        svBC3 wStar g HStar L δ u := by
    rw [svBC3, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun y hy ↦ ?_
    rw [hbc3 y hy]
    have hfac :
        ((wStar - Real.sqrt (g * HStar)) * (β * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) +
            wStar * (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 +
            (wStar + Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) *
          δ ![L, y] =
        wStar * ((svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ ![L, y]) +
          (((wStar - Real.sqrt (g * HStar)) * β + (wStar + Real.sqrt (g * HStar))) *
            (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) * δ ![L, y] := by ring
    rw [hfac]
    have hrem : 0 ≤ (((wStar - Real.sqrt (g * HStar)) * β + (wStar + Real.sqrt (g * HStar))) *
        (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) * δ ![L, y] :=
      mul_nonneg (mul_nonneg hcoeff (sq_nonneg _)) (hδ y hy)
    linarith
  have hnonneg :
      0 ≤ wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ ![L, y] := by
    refine mul_nonneg hw ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
    exact mul_nonneg (sq_nonneg _) (hδ y (Ioc_subset_Icc_self hy))
  exact ⟨hge, le_trans hnonneg hge⟩

/-- Solid-wall equivalence on the top boundary $[0, L] \times \{1\}$
(`\eqref{contr:boundary_part_4}`, line 1116): $v = 0 \iff \tilde{h} - v = \tilde{h} + v
\implies v_1^2 = v_3^2$. -/
theorem svSolidWall_top_iff (h w v : ℝ) :
    (v = 0 ↔ h - v = h + v) ∧
      (v = 0 → (svCharToPrim 0 1 ![h, w, v] 0) ^ 2 =
        (svCharToPrim 0 1 ![h, w, v] 2) ^ 2) := by
  refine ⟨⟨fun hv ↦ by simp [hv], fun heq ↦ by linarith⟩, fun hv ↦ ?_⟩
  simp [svCharToPrim_part4, hv]

/-- **Part IV vanishing (line 1124):**
Under the solid-wall condition $v(x, 1) = 0$ for $x \in [0, L]$, $BC^{(IV)} = 0$. -/
theorem svBC4_eq_zero {g HStar L : ℝ} (hL : 0 ≤ L) (δ : (Fin 2 → ℝ) → ℝ)
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hwall : ∀ x ∈ Icc (0 : ℝ) L, u ![x, 1] 2 = 0) :
    svBC4 g HStar L δ u = 0 := by
  rw [svBC4, intervalIntegral.integral_of_le hL]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hv := hwall x (Ioc_subset_Icc_self hx)
  have hsq : (svCharToPrim 0 1 (u ![x, 1]) 0) ^ 2 =
      (svCharToPrim 0 1 (u ![x, 1]) 2) ^ 2 := by
    simp [svCharToPrim_part4, hv]
  rw [hsq]; simp

end BoundaryIntegrals

section SpillwayCoupling

/-- Affine change of variables $x = \frac{L}{3}(y + 1)$ mapping $[0, 1]$ onto $[L/3, 2L/3]$
(lines 1139–1145). -/
theorem svSpillway_change_of_variables {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    ∫ x in (L / 3)..(2 * L / 3), f x =
      (L / 3) * ∫ y in (0 : ℝ)..1, f ((L / 3) * (y + 1)) := by
  have hc : L / 3 ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_add (f := f) (a := 0) (b := 1) hc (L / 3)
  have ha : (L / 3) * 0 + L / 3 = L / 3 := by ring
  have hb : (L / 3) * 1 + L / 3 = 2 * L / 3 := by ring
  rw [ha, hb, smul_eq_mul] at hcomp
  have hfun : (fun y : ℝ ↦ f ((L / 3) * y + L / 3)) = fun y ↦ f ((L / 3) * (y + 1)) := by
    ext y; congr 1; ring
  rw [hfun] at hcomp
  calc
    ∫ x in (L / 3)..(2 * L / 3), f x
      = (L / 3) * ((L / 3)⁻¹ * ∫ x in (L / 3)..(2 * L / 3), f x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    _ = (L / 3) * ∫ y in (0 : ℝ)..1, f ((L / 3) * (y + 1)) := by rw [← hcomp]

/-- Rewriting the remainder functional $\mathcal{R}$ in primitive variables after the spillway
change of variables $x = \frac{L}{3}(y + 1)$ (lines 1134–1145). -/
theorem svBoundary_remainder_eq {wStar g HStar L : ℝ} (hL : 0 < L)
    (δ : (Fin 2 → ℝ) → ℝ) (u : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    -wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ ![0, y] +
      Real.sqrt (g * HStar) *
        ∫ x in (L / 3)..(2 * L / 3),
          ((svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2 -
            (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2) * δ ![x, 0] =
    -wStar * ∫ y in (0 : ℝ)..1, (u ![0, y] 2) ^ 2 * δ ![0, y] +
      (L / 3) * Real.sqrt (g * HStar) *
        ∫ y in (0 : ℝ)..1,
          ((1 / 2 : ℝ) * (u ![(L / 3) * (y + 1), 0] 0 - u ![(L / 3) * (y + 1), 0] 2) ^ 2 -
            (1 / 2 : ℝ) * (u ![(L / 3) * (y + 1), 0] 0 + u ![(L / 3) * (y + 1), 0] 2) ^ 2) *
            δ ![(L / 3) * (y + 1), 0] := by
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [svSpillway_change_of_variables hL, ← mul_assoc,
    mul_comm (Real.sqrt (g * HStar)) (L / 3)]
  congr! 2
  simp [svCharToPrim_part1, svCharToPrim_part2, mul_pow, hs2]

/-- Quadratic coupling equivalence on $\{0\} \times [0, 1]$ (`\eqref{contr_b:boundary_part_1}`,
line 1152):
$v_2(0, y)^2 = \gamma v_3\left(\frac{L}{3}(y+1), 0\right)^2 \iff
v(0, y)^2 = \frac{\gamma}{2} [\tilde{h} - v]^2\left(\frac{L}{3}(y+1), 0\right)$. -/
theorem svCoupling_left_sq_iff (γ vLeft hSpill vSpill : ℝ) :
    (-vLeft) ^ 2 = γ * ((Real.sqrt 2)⁻¹ * (hSpill - vSpill)) ^ 2 ↔
      vLeft ^ 2 = γ * ((1 / 2 : ℝ) * (hSpill - vSpill) ^ 2) := by
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [neg_sq, mul_pow, hs2]

/-- Quadratic coupling equivalence on the spillway $[L/3, 2L/3] \times \{0\}$
(`\eqref{contr_b:boundary_part_2}`, line 1153):
$v_1(x, 0)^2 = \varepsilon v_3(x, 0)^2 \iff [\tilde{h} + v]^2(x, 0) =
\varepsilon [\tilde{h} - v]^2(x, 0)$. -/
theorem svCoupling_spillway_sq_iff (ε hSpill vSpill : ℝ) :
    ((Real.sqrt 2)⁻¹ * (hSpill + vSpill)) ^ 2 = ε * ((Real.sqrt 2)⁻¹ * (hSpill - vSpill)) ^ 2 ↔
      (hSpill + vSpill) ^ 2 = ε * (hSpill - vSpill) ^ 2 := by
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, mul_pow, hs2]
  constructor <;> intro h <;> linarith

/-- Pointwise coupled spillway nonnegativity (lines 1160–1168):
$-\gamma w^* \delta(0) + \frac{L}{3}(1 - \varepsilon)\sqrt{gH^*}\delta(\frac{L}{3}(y+1)) \ge 0$
whenever $\delta(0) \le 2L$, $\delta(\frac{L}{3}(y+1)) \ge 2L - \frac{L}{3}(y+1)$, and
$\varepsilon \le 1$, $0 \le \gamma \le (1 - \varepsilon)\frac{2L}{9}\frac{\sqrt{gH^*}}{w^*}$. -/
theorem svSpillway_coupling_nonneg {wStar g HStar L ε γ y : ℝ} {δ : ℝ → ℝ}
    (hw : 0 < wStar) (hL : 0 < L) (hε_le : ε ≤ 1) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ (1 - ε) * (2 * L / 9) * (Real.sqrt (g * HStar) / wStar))
    (hy_le : y ≤ 1) (hδ0 : δ 0 ≤ 2 * L)
    (hδx : 2 * L - (L / 3) * (y + 1) ≤ δ ((L / 3) * (y + 1))) :
    0 ≤ -γ * wStar * δ 0 +
      (L / 3) * (1 - ε) * Real.sqrt (g * HStar) * δ ((L / 3) * (y + 1)) := by
  have hs_nonneg : 0 ≤ Real.sqrt (g * HStar) := Real.sqrt_nonneg _
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε_le
  have hγw : γ * wStar ≤ (1 - ε) * (2 * L / 9) * Real.sqrt (g * HStar) := by
    have h1 : γ ≤ ((1 - ε) * (2 * L / 9) * Real.sqrt (g * HStar)) / wStar := by
      simpa [mul_div_assoc] using hγ_le
    exact (le_div_iff₀ hw).mp h1
  have hx_bound : 4 * L / 3 ≤ δ ((L / 3) * (y + 1)) := by
    have hy1 : (L / 3) * (y + 1) ≤ 2 * L / 3 := by nlinarith
    linarith
  have hterm1 : -2 * L * (γ * wStar) ≤ -γ * wStar * δ 0 := by
    nlinarith [mul_nonneg hγ_nonneg (le_of_lt hw)]
  have hterm2 : (L / 3) * (1 - ε) * Real.sqrt (g * HStar) * (4 * L / 3) ≤
      (L / 3) * (1 - ε) * Real.sqrt (g * HStar) * δ ((L / 3) * (y + 1)) :=
    mul_le_mul_of_nonneg_left hx_bound (by positivity)
  nlinarith

/-- Full integral boundary dissipation nonnegativity $\mathcal{BC} = BC^{(I)} + BC^{(II)} +
BC^{(III)} + BC^{(IV)} \ge 0$ for any weight $\delta(x, y) = \delta_0(x)$ satisfying
$0 \le \delta_0(x)$ on $[0, L]$, $\delta_0(0) \le 2L$, and $\delta_0(\frac{L}{3}(y+1)) \ge
2L - \frac{L}{3}(y+1)$ for $y \in [0, 1]$. -/
theorem svBoundarySum_nonneg {wStar g HStar L α β ε γ : ℝ}
    (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) (hL : 0 < L)
    (hα_le : α ≤ (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar))
    (hβ_le : β ≤ (Real.sqrt (g * HStar) + wStar) / (Real.sqrt (g * HStar) - wStar))
    (hε_le : ε ≤ 1) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ (1 - ε) * (2 * L / 9) * (Real.sqrt (g * HStar) / wStar))
    {δ₀ : ℝ → ℝ}
    (hδ_nonneg : ∀ x ∈ Icc (0 : ℝ) L, 0 ≤ δ₀ x)
    (hδ0 : δ₀ 0 ≤ 2 * L)
    (hδx : ∀ y ∈ Icc (0 : ℝ) 1, 2 * L - (L / 3) * (y + 1) ≤ δ₀ ((L / 3) * (y + 1)))
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hu_cont : ContinuousOn u (Icc ![0, 0] ![L, 1]))
    (hδ_cont : ContinuousOn δ₀ (Icc 0 L))
    (hbc1 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 = α * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2)
    (hbc1_coup : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 =
        γ * (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2)
    (hbc2_wall : ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, u ![x, 0] 2 = 0)
    (hbc2_spill : ∀ x ∈ Icc (L / 3) (2 * L / 3),
      (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 = ε * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2)
    (hbc3 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 = β * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2)
    (hbc4 : ∀ x ∈ Icc (0 : ℝ) L, u ![x, 1] 2 = 0) :
    0 ≤ svBC1 wStar g HStar (fun p ↦ δ₀ (p 0)) u +
      svBC2 g HStar L (fun p ↦ δ₀ (p 0)) u +
      svBC3 wStar g HStar L (fun p ↦ δ₀ (p 0)) u +
      svBC4 g HStar L (fun p ↦ δ₀ (p 0)) u := by
  have hu_comp_cont : ∀ i : Fin 3, ContinuousOn (fun p : Fin 2 → ℝ ↦ u p i) (Icc ![0, 0] ![L, 1]) :=
    fun i ↦ (continuous_apply i).comp_continuousOn hu_cont
  have hseg_left : ContinuousOn (fun y : ℝ ↦ (![0, y] : Fin 2 → ℝ)) (Icc 0 1) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact continuousOn_const
    · exact continuousOn_id
  have hseg_right : ContinuousOn (fun y : ℝ ↦ (![L, y] : Fin 2 → ℝ)) (Icc 0 1) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact continuousOn_const
    · exact continuousOn_id
  have hseg_bot : ContinuousOn (fun x : ℝ ↦ (![x, 0] : Fin 2 → ℝ)) (Icc 0 L) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    fin_cases j
    · exact continuousOn_id
    · exact continuousOn_const
  have hleft_mem : ∀ y ∈ Icc (0 : ℝ) 1, (![0, y] : Fin 2 → ℝ) ∈ Icc ![0, 0] ![L, 1] := by
    intro y hy
    rw [Set.mem_Icc]; constructor <;> intro j <;> fin_cases j <;>
      simp [le_of_lt hL, hy.1, hy.2]
  have hright_mem : ∀ y ∈ Icc (0 : ℝ) 1, (![L, y] : Fin 2 → ℝ) ∈ Icc ![0, 0] ![L, 1] := by
    intro y hy
    rw [Set.mem_Icc]; constructor <;> intro j <;> fin_cases j <;>
      simp [le_of_lt hL, hy.1, hy.2]
  have hbot_mem : ∀ x ∈ Icc (0 : ℝ) L, (![x, 0] : Fin 2 → ℝ) ∈ Icc ![0, 0] ![L, 1] := by
    intro x hx
    rw [Set.mem_Icc]; constructor <;> intro j <;> fin_cases j <;>
      simp [hx.1, hx.2]
  have hu_left : ∀ i : Fin 3, ContinuousOn (fun y : ℝ ↦ u ![0, y] i) (Icc 0 1) :=
    fun i ↦ (hu_comp_cont i).comp hseg_left hleft_mem
  have hu_right : ∀ i : Fin 3, ContinuousOn (fun y : ℝ ↦ u ![L, y] i) (Icc 0 1) :=
    fun i ↦ (hu_comp_cont i).comp hseg_right hright_mem
  have hu_bot : ∀ i : Fin 3, ContinuousOn (fun x : ℝ ↦ u ![x, 0] i) (Icc 0 L) :=
    fun i ↦ (hu_comp_cont i).comp hseg_bot hbot_mem
  have hint_bc1_lhs : IntervalIntegrable
      (fun y ↦ -wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ₀ 0)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hcont : ContinuousOn (fun y : ℝ ↦ -wStar * ((-u ![0, y] 2) ^ 2 * δ₀ 0)) (Icc 0 1) :=
      continuousOn_const.mul (((hu_left 2).neg.pow 2).mul continuousOn_const)
    refine hcont.congr fun y _ ↦ ?_
    simp [svCharToPrim_part1]
  have hint_bc1_rhs : IntervalIntegrable
      (fun y ↦
        ((-wStar - Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 -
          wStar * (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 +
          (-wStar + Real.sqrt (g * HStar)) * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2) *
          δ₀ 0) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hcont : ContinuousOn
        (fun y : ℝ ↦
          ((-wStar - Real.sqrt (g * HStar)) * ((Real.sqrt 2)⁻¹ * (u ![0, y] 0 + u ![0, y] 1)) ^ 2 -
            wStar * (-u ![0, y] 2) ^ 2 +
            (-wStar + Real.sqrt (g * HStar)) *
              ((Real.sqrt 2)⁻¹ * (u ![0, y] 0 - u ![0, y] 1)) ^ 2) *
            δ₀ 0) (Icc 0 1) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_left 0).add (hu_left 1))).pow 2)
      · exact continuousOn_const.mul ((hu_left 2).neg.pow 2)
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_left 0).sub (hu_left 1))).pow 2)
    refine hcont.congr fun y _ ↦ ?_
    simp [svCharToPrim_part1]
  have hint_bc2_all : ContinuousOn
      (fun x : ℝ ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ₀ x) (Icc 0 L) := by
    have hcont : ContinuousOn
        (fun x : ℝ ↦
          ((-Real.sqrt (g * HStar)) * ((Real.sqrt 2)⁻¹ * (u ![x, 0] 0 + u ![x, 0] 2)) ^ 2 +
            Real.sqrt (g * HStar) * ((Real.sqrt 2)⁻¹ * (u ![x, 0] 0 - u ![x, 0] 2)) ^ 2) *
            δ₀ x) (Icc 0 L) := by
      refine ContinuousOn.mul (ContinuousOn.add ?_ ?_) hδ_cont
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_bot 0).add (hu_bot 2))).pow 2)
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_bot 0).sub (hu_bot 2))).pow 2)
    refine hcont.congr fun x _ ↦ ?_
    simp [svCharToPrim_part2]
  have hint_bc2_1 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ₀ x) volume 0 (L / 3) := by
    refine (hint_bc2_all.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (by linarith)
  have hint_bc2_2 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ₀ x) volume (L / 3) (2 * L / 3) := by
    refine (hint_bc2_all.mono
      (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint_bc2_3 : IntervalIntegrable
      (fun x ↦
        ((-Real.sqrt (g * HStar)) * (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 +
          Real.sqrt (g * HStar) * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2) *
          δ₀ x) volume (2 * L / 3) L := by
    refine (hint_bc2_all.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
      (by linarith)
  have hint_bc3_lhs : IntervalIntegrable
      (fun y ↦ wStar * ((svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 * δ₀ L)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hcont : ContinuousOn (fun y : ℝ ↦ wStar * ((u ![L, y] 2) ^ 2 * δ₀ L)) (Icc 0 1) :=
      continuousOn_const.mul (((hu_right 2).pow 2).mul continuousOn_const)
    refine hcont.congr fun y _ ↦ ?_
    simp [svCharToPrim_part3]
  have hint_bc3_rhs : IntervalIntegrable
      (fun y ↦
        ((wStar - Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 +
          wStar * (svCharToPrim 1 0 (u ![L, y]) 1) ^ 2 +
          (wStar + Real.sqrt (g * HStar)) * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2) *
          δ₀ L) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hcont : ContinuousOn
        (fun y : ℝ ↦
          ((wStar - Real.sqrt (g * HStar)) * ((Real.sqrt 2)⁻¹ * (u ![L, y] 0 - u ![L, y] 1)) ^ 2 +
            wStar * (u ![L, y] 2) ^ 2 +
            (wStar + Real.sqrt (g * HStar)) * ((Real.sqrt 2)⁻¹ * (u ![L, y] 0 + u ![L, y] 1)) ^ 2) *
            δ₀ L) (Icc 0 1) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_right 0).sub (hu_right 1))).pow 2)
      · exact continuousOn_const.mul ((hu_right 2).pow 2)
      · exact continuousOn_const.mul
          ((continuousOn_const.mul ((hu_right 0).add (hu_right 1))).pow 2)
    refine hcont.congr fun y _ ↦ ?_
    simp [svCharToPrim_part3]
  have h1 := svBC1_ge (δ := fun p ↦ δ₀ (p 0)) (le_of_lt hw) hsub hα_le
    (fun y _ ↦ hδ_nonneg 0 ⟨le_rfl, le_of_lt hL⟩) hbc1 hint_bc1_lhs hint_bc1_rhs
  have h2 := svBC2_eq_spillway (δ := fun p ↦ δ₀ (p 0)) (le_of_lt hL) hbc2_wall
    hint_bc2_1 hint_bc2_2 hint_bc2_3
  have h3 := (svBC3_ge (δ := fun p ↦ δ₀ (p 0)) (le_of_lt hw) hsub hβ_le
    (fun y _ ↦ hδ_nonneg L ⟨le_of_lt hL, le_rfl⟩) hbc3 hint_bc3_lhs hint_bc3_rhs).2
  have h4 := svBC4_eq_zero (g := g) (HStar := HStar) (le_of_lt hL) (fun p ↦ δ₀ (p 0)) hbc4
  simp only [Matrix.cons_val_zero] at h1 h2
  set L₁ : ℝ :=
    -wStar * ∫ y in (0 : ℝ)..1, (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ₀ 0
  set R₁ : ℝ :=
    ∫ y in (0 : ℝ)..1, -wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ₀ 0)
  set L₂ : ℝ :=
    Real.sqrt (g * HStar) *
      ∫ x in (L / 3)..(2 * L / 3),
        ((svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2 -
          (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2) * δ₀ x
  set R₂ : ℝ :=
    ∫ y in (0 : ℝ)..1,
      (L / 3) * Real.sqrt (g * HStar) *
        (((svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2 -
          (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 0) ^ 2) *
          δ₀ ((L / 3) * (y + 1)))
  have hrem_nn : 0 ≤ L₁ + L₂ := by
    have hint_lhs : L₁ = R₁ := (intervalIntegral.integral_const_mul (-wStar) _).symm
    have hint_rhs : L₂ = R₂ := by
      dsimp only [L₂, R₂]
      rw [svSpillway_change_of_variables hL, ← mul_assoc,
        mul_comm (Real.sqrt (g * HStar)) (L / 3),
        ← intervalIntegral.integral_const_mul]
    have hstep1 :
        L₁ + L₂ =
        ∫ y in (0 : ℝ)..1,
          (-wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ₀ 0) +
            (L / 3) * Real.sqrt (g * HStar) *
              (((svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2 -
                (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 0) ^ 2) *
                δ₀ ((L / 3) * (y + 1)))) := by
      have hint_rhs_int : IntervalIntegrable
          (fun y : ℝ ↦
            (L / 3) * Real.sqrt (g * HStar) *
              (((svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2 -
                (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 0) ^ 2) *
                δ₀ ((L / 3) * (y + 1)))) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le zero_le_one]
        have hmap : ContinuousOn (fun y : ℝ ↦ (L / 3) * (y + 1)) (Icc 0 1) :=
          continuousOn_const.mul (continuousOn_id.add continuousOn_const)
        have hmaps : Set.MapsTo (fun y : ℝ ↦ (L / 3) * (y + 1)) (Icc 0 1) (Icc 0 L) := by
          intro y hy
          exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
        have hcomp := (continuousOn_const (c := L / 3)).mul (hint_bc2_all.comp hmap hmaps)
        refine hcomp.congr fun y _ ↦ ?_
        simp only [Pi.mul_apply, Function.comp_apply]; ring
      have hadd := intervalIntegral.integral_add hint_bc1_lhs hint_rhs_int
      exact ((congrArg (· + L₂) hint_lhs).trans
        (congrArg (R₁ + ·) hint_rhs)).trans hadd.symm
    rw [hstep1, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg measurableSet_Ioc fun y hy_oc ↦ ?_
    have hy : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy_oc
    have hx_mem : (L / 3) * (y + 1) ∈ Icc (L / 3) (2 * L / 3) :=
      ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have hcoup := hbc1_coup y hy
    have hspill := hbc2_spill ((L / 3) * (y + 1)) hx_mem
    have hpt := svSpillway_coupling_nonneg hw hL hε_le hγ_nonneg hγ_le hy.2 hδ0 (hδx y hy)
    have hfac :
        -wStar * ((svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 * δ₀ 0) +
          (L / 3) * Real.sqrt (g * HStar) *
            (((svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2 -
              (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 0) ^ 2) *
              δ₀ ((L / 3) * (y + 1))) =
        (-γ * wStar * δ₀ 0 +
          (L / 3) * (1 - ε) * Real.sqrt (g * HStar) * δ₀ ((L / 3) * (y + 1))) *
          (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2 := by
      rw [hcoup, hspill]; ring
    rw [hfac]
    exact mul_nonneg hpt (sq_nonneg _)
  calc
    (0 : ℝ) ≤ L₁ + L₂ := hrem_nn
    _ ≤ svBC1 wStar g HStar (fun p ↦ δ₀ (p 0)) u +
          svBC2 g HStar L (fun p ↦ δ₀ (p 0)) u +
          svBC3 wStar g HStar L (fun p ↦ δ₀ (p 0)) u +
          svBC4 g HStar L (fun p ↦ δ₀ (p 0)) u := by
        rw [h2, h4]; linarith [h1, h3]

/-- Boundary dissipation nonnegativity for the exponential weight
$\delta_{\mathrm{HT}}(x) = \exp(\ln(2L) - x/(2L))$ (`\eqref{def:weight_fun}`, line 581). -/
theorem svBoundarySum_nonneg_weightHT {wStar g HStar L α β ε γ : ℝ}
    (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) (hL : 0 < L)
    (hα_le : α ≤ (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar))
    (hβ_le : β ≤ (Real.sqrt (g * HStar) + wStar) / (Real.sqrt (g * HStar) - wStar))
    (hε_le : ε ≤ 1) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ (1 - ε) * (2 * L / 9) * (Real.sqrt (g * HStar) / wStar))
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hu_cont : ContinuousOn u (Icc ![0, 0] ![L, 1]))
    (hbc1 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 = α * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2)
    (hbc1_coup : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 =
        γ * (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2)
    (hbc2_wall : ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, u ![x, 0] 2 = 0)
    (hbc2_spill : ∀ x ∈ Icc (L / 3) (2 * L / 3),
      (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 = ε * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2)
    (hbc3 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 = β * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2)
    (hbc4 : ∀ x ∈ Icc (0 : ℝ) L, u ![x, 1] 2 = 0) :
    0 ≤ svBC1 wStar g HStar (fun p ↦ svWeightHT L (p 0)) u +
      svBC2 g HStar L (fun p ↦ svWeightHT L (p 0)) u +
      svBC3 wStar g HStar L (fun p ↦ svWeightHT L (p 0)) u +
      svBC4 g HStar L (fun p ↦ svWeightHT L (p 0)) u := by
  refine svBoundarySum_nonneg hw hsub hL hα_le hβ_le hε_le hγ_nonneg hγ_le
    (fun x _ ↦ le_of_lt (svWeightHT_pos L x))
    (le_of_eq (svWeightHT_zero hL))
    (fun y _ ↦ svWeightHT_ge_svWeightYY hL ((L / 3) * (y + 1)))
    hu_cont ?_ hbc1 hbc1_coup hbc2_wall hbc2_spill hbc3 hbc4
  refine (Real.continuous_exp.comp
    (continuous_const.sub (continuous_id.div_const (2 * L)))).continuousOn

/-- Boundary dissipation nonnegativity for the linear Yang–Yong weight
$\delta_{\mathrm{YY}}(x) = 2L - x$ (`\eqref{def:weight_fun}`, line 582). -/
theorem svBoundarySum_nonneg_weightYY {wStar g HStar L α β ε γ : ℝ}
    (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar)) (hL : 0 < L)
    (hα_le : α ≤ (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar))
    (hβ_le : β ≤ (Real.sqrt (g * HStar) + wStar) / (Real.sqrt (g * HStar) - wStar))
    (hε_le : ε ≤ 1) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ (1 - ε) * (2 * L / 9) * (Real.sqrt (g * HStar) / wStar))
    {u : (Fin 2 → ℝ) → Fin 3 → ℝ}
    (hu_cont : ContinuousOn u (Icc ![0, 0] ![L, 1]))
    (hbc1 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 0) ^ 2 = α * (svCharToPrim (-1) 0 (u ![0, y]) 2) ^ 2)
    (hbc1_coup : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (u ![0, y]) 1) ^ 2 =
        γ * (svCharToPrim 0 (-1) (u ![(L / 3) * (y + 1), 0]) 2) ^ 2)
    (hbc2_wall : ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, u ![x, 0] 2 = 0)
    (hbc2_spill : ∀ x ∈ Icc (L / 3) (2 * L / 3),
      (svCharToPrim 0 (-1) (u ![x, 0]) 0) ^ 2 = ε * (svCharToPrim 0 (-1) (u ![x, 0]) 2) ^ 2)
    (hbc3 : ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim 1 0 (u ![L, y]) 0) ^ 2 = β * (svCharToPrim 1 0 (u ![L, y]) 2) ^ 2)
    (hbc4 : ∀ x ∈ Icc (0 : ℝ) L, u ![x, 1] 2 = 0) :
    0 ≤ svBC1 wStar g HStar (fun p ↦ svWeightYY L (p 0)) u +
      svBC2 g HStar L (fun p ↦ svWeightYY L (p 0)) u +
      svBC3 wStar g HStar L (fun p ↦ svWeightYY L (p 0)) u +
      svBC4 g HStar L (fun p ↦ svWeightYY L (p 0)) u := by
  refine svBoundarySum_nonneg hw hsub hL hα_le hβ_le hε_le hγ_nonneg hγ_le
    (fun x hx ↦ le_of_lt (svWeightYY_pos_on_Icc hL hx.2))
    (by simp [svWeightYY_apply])
    (fun y _ ↦ le_rfl)
    hu_cont (continuous_const.sub continuous_id).continuousOn
    hbc1 hbc1_coup hbc2_wall hbc2_spill hbc3 hbc4

end SpillwayCoupling

section FeedbackControls

/-- Linear characteristic feedback laws (`\eqref{contr_a_charvar_bp1}`–`\eqref{contr_charvar_bp4}`,
lines 1179–1205) imply the quadratic energy-dissipation relations. -/
theorem svLinearControls_imply_quad {α γ ε β v₁ v₂ v₃ v₃Spill : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hβ : 0 ≤ β) :
    (v₁ = Real.sqrt α * v₃ → v₁ ^ 2 = α * v₃ ^ 2) ∧
    (v₂ = -Real.sqrt γ * v₃Spill → v₂ ^ 2 = γ * v₃Spill ^ 2) ∧
    (v₁ = Real.sqrt ε * v₃ → v₁ ^ 2 = ε * v₃ ^ 2) ∧
    (v₁ = Real.sqrt β * v₃ → v₁ ^ 2 = β * v₃ ^ 2) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mul_pow, Real.sq_sqrt hα]
  · rw [h, mul_pow, neg_sq, Real.sq_sqrt hγ]
  · rw [h, mul_pow, Real.sq_sqrt hε]
  · rw [h, mul_pow, Real.sq_sqrt hβ]

/-- Primitive-variable equivalence on $\{0\} \times [0, 1]$ (`\eqref{contr_a_primvar_bp1}`,
line 1238):
$v_1(0, y) = \sqrt{\alpha} v_3(0, y) \iff \tilde{h} + w = \sqrt{\alpha}(\tilde{h} - w) \iff
w = -\frac{1 - \sqrt{\alpha}}{1 + \sqrt{\alpha}}\tilde{h}$. -/
theorem svControl_left_char_iff_prim (α h w : ℝ) :
    h + w = Real.sqrt α * (h - w) ↔
      w = -((1 - Real.sqrt α) / (1 + Real.sqrt α)) * h := by
  have hpos : 1 + Real.sqrt α ≠ 0 := by linarith [Real.sqrt_nonneg α]
  constructor
  · intro heq
    apply mul_left_cancel₀ hpos
    have hlin : (1 + Real.sqrt α) * w = -(1 - Real.sqrt α) * h := by linear_combination heq
    rw [hlin]
    field_simp [hpos]
  · intro hw_eq
    rw [hw_eq]
    field_simp [hpos]
    ring

/-- Primitive-variable equivalence on the spillway $[L/3, 2L/3] \times \{0\}$
(`\eqref{contr_b_primvar_bp2}`, line 1248):
$v_1(x, 0) = \sqrt{\varepsilon} v_3(x, 0) \iff \tilde{h} + v = \sqrt{\varepsilon}(\tilde{h} - v)
\iff v = -\frac{1 - \sqrt{\varepsilon}}{1 + \sqrt{\varepsilon}}\tilde{h}$. -/
theorem svControl_spillway_char_iff_prim (ε h v : ℝ) :
    h + v = Real.sqrt ε * (h - v) ↔
      v = -((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) * h :=
  svControl_left_char_iff_prim ε h v

/-- Coupled transverse velocity control on $\{0\} \times [0, 1]$
(`\eqref{contr_b_primvar_bp1}`, line 1239):
$v(0, y) = \frac{\sqrt{2\gamma}}{1 + \sqrt{\varepsilon}}
\tilde{h}\left(\frac{L}{3}(y + 1), 0\right)$. -/
theorem svControl_left_transverse_prim {ε γ vLeft hSpill vSpill : ℝ}
    (hvLeft : -vLeft = -Real.sqrt γ * ((Real.sqrt 2)⁻¹ * (hSpill - vSpill)))
    (hvSpill : vSpill = -((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) * hSpill) :
    vLeft = Real.sqrt (2 * γ) / (1 + Real.sqrt ε) * hSpill := by
  have hpos : 1 + Real.sqrt ε ≠ 0 := by linarith [Real.sqrt_nonneg ε]
  have h2γ : Real.sqrt (2 * γ) = Real.sqrt 2 * Real.sqrt γ := Real.sqrt_mul (by norm_num) γ
  rw [hvSpill] at hvLeft
  have hinner : hSpill - -((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) * hSpill =
      2 / (1 + Real.sqrt ε) * hSpill := by
    field_simp [hpos]; ring
  rw [hinner] at hvLeft
  have h1 : vLeft = Real.sqrt γ * ((Real.sqrt 2)⁻¹ * (2 / (1 + Real.sqrt ε) * hSpill)) := by
    linarith [congrArg Neg.neg hvLeft]
  rw [h1, h2γ]
  have hstep : (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) = Real.sqrt 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  calc
    Real.sqrt γ * ((Real.sqrt 2)⁻¹ * (2 / (1 + Real.sqrt ε) * hSpill))
      = (Real.sqrt γ * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2))) /
          (1 + Real.sqrt ε) * hSpill := by
        rw [Real.mul_self_sqrt (by norm_num)]; ring
    _ = Real.sqrt 2 * Real.sqrt γ / (1 + Real.sqrt ε) * hSpill := by
        rw [hstep]; ring

/-- Primitive-variable equivalence on $\{L\} \times [0, 1]$ (`\eqref{contr_primvar_bp3}`,
line 1256):
$v_1(L, y) = \sqrt{\beta} v_3(L, y) \iff \tilde{h} - w = \sqrt{\beta}(\tilde{h} + w) \iff
w = \frac{1 - \sqrt{\beta}}{1 + \sqrt{\beta}}\tilde{h}$. -/
theorem svControl_right_char_iff_prim (β h w : ℝ) :
    h - w = Real.sqrt β * (h + w) ↔
      w = ((1 - Real.sqrt β) / (1 + Real.sqrt β)) * h := by
  have hpos : 1 + Real.sqrt β ≠ 0 := by linarith [Real.sqrt_nonneg β]
  constructor
  · intro heq
    apply mul_left_cancel₀ hpos
    have hlin : (1 + Real.sqrt β) * w = (1 - Real.sqrt β) * h := by linear_combination -heq
    rw [hlin]
    field_simp [hpos]
  · intro hw_eq
    rw [hw_eq]
    field_simp [hpos]
    ring

/-- Identification of the boundary feedback gains with the Yang and Yong (2024) parameters
$k_1 = \sqrt{\beta}$, $k_2 = \sqrt{\alpha}$, $k_3 = \sqrt{\varepsilon}$, and
$k_4 = \sqrt{\gamma/2}$ (line 1272). -/
theorem svYangYong_gain_identities {k₁ k₂ k₃ k₄ α β ε γ : ℝ}
    (hk₁ : k₁ = Real.sqrt β) (hk₂ : k₂ = Real.sqrt α)
    (hk₃ : k₃ = Real.sqrt ε) (hk₄ : k₄ = Real.sqrt (γ / 2)) :
    (1 - Real.sqrt β) / (1 + Real.sqrt β) = (1 - k₁) / (1 + k₁) ∧
      -((1 - Real.sqrt α) / (1 + Real.sqrt α)) = -(1 - k₂) / (1 + k₂) ∧
      -((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) = -(1 - k₃) / (1 + k₃) ∧
      Real.sqrt (2 * γ) / (1 + Real.sqrt ε) = 2 * k₄ / (1 + k₃) := by
  rw [hk₁, hk₂, hk₃, hk₄]
  refine ⟨rfl, by ring, by ring, ?_⟩
  congr 1
  have h2 : Real.sqrt (2 * γ) = 2 * Real.sqrt (γ / 2) := by
    calc
      Real.sqrt (2 * γ) = Real.sqrt (4 * (γ / 2)) := by ring_nf
      _ = Real.sqrt (2 ^ 2 * (γ / 2)) := by norm_num
      _ = 2 * Real.sqrt (γ / 2) := by
        rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  rw [h2]

/-- End-to-end exponential $L^2$ stabilization on $\Omega = [0, L] \times [0, 1]$: combining the
repaired LMI feasibility (`sv_modifiedLMI_feasible`), box boundary flux identity
(`svBoundarySum_eq_boxBoundarySum`), and coupled spillway boundary dissipation
(`svBoundarySum_nonneg_weightHT`), classical solutions satisfy
$L_1(t) \le L_1(0) e^{-\frac{C}{2L} t}$ for all $t \ge 0$. -/
theorem sv_exp_decay_rect_box {wStar g HStar k l L C α β ε γ : ℝ}
    (hg : 0 < g) (hH : 0 < HStar) (hw : 0 < wStar) (hsub : wStar < Real.sqrt (g * HStar))
    (hk : 0 < k) (hL : 0 < L) (hC_pos : 0 < C)
    (hC_le : C ≤ wStar + 2 * L * k - Real.sqrt (4 * L ^ 2 * k ^ 2 + g * HStar))
    (hα_le : α ≤ (Real.sqrt (g * HStar) - wStar) / (Real.sqrt (g * HStar) + wStar))
    (hβ_le : β ≤ (Real.sqrt (g * HStar) + wStar) / (Real.sqrt (g * HStar) - wStar))
    (hε_le : ε ≤ 1) (hγ_nonneg : 0 ≤ γ)
    (hγ_le : γ ≤ (1 - ε) * (2 * L / 9) * (Real.sqrt (g * HStar) / wStar))
    {w wt : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ}
    {Dw : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) ↦ w p.1 p.2) (Ici 0 ×ˢ Icc ![0, 0] ![L, 1]))
    (hw_x : ∀ t ∈ Ici (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Ioo ((![0, 0] : Fin 2 → ℝ) i)
      ((![L, 1] : Fin 2 → ℝ) i)), HasFDerivAt (w t) (Dw t x) x)
    (hw_t : ∀ t ∈ Ioi (0 : ℝ),
      ∃ δt > 0, Metric.ball t δt ⊆ Ioi 0 ∧
        AEStronglyMeasurable
          (fun x ↦ 2 * (w t x ⬝ᵥ wt t x) * Real.exp (sscLinearPotential ![-1, 0] (2 * L) x))
          (volume.restrict (Icc ![0, 0] ![L, 1])) ∧
        (∃ bound : (Fin 2 → ℝ) → ℝ,
          Integrable bound (volume.restrict (Icc ![0, 0] ![L, 1])) ∧
          ∀ᵐ x ∂(volume.restrict (Icc ![0, 0] ![L, 1])), ∀ s ∈ Metric.ball t δt,
            ‖2 * (w s x ⬝ᵥ wt s x) * Real.exp (sscLinearPotential ![-1, 0] (2 * L) x)‖ ≤
              bound x) ∧
        ∀ᵐ x ∂(volume.restrict (Icc ![0, 0] ![L, 1])), ∀ s ∈ Metric.ball t δt,
          HasDerivAt (fun s' ↦ w s' x) (wt s x) s)
    (hdiv_int : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ ∑ j : Fin 2,
        (2 * (w t x ⬝ᵥ (![svA1 wStar g HStar, svA2 g HStar] j *ᵥ Dw t x (Pi.single j 1))) +
          sscLinearPotentialFDeriv ![-1, 0] (2 * L) (Pi.single j 1) *
            (w t x ⬝ᵥ (![svA1 wStar g HStar, svA2 g HStar] j *ᵥ w t x))) *
          Real.exp (sscLinearPotential ![-1, 0] (2 * L) x)) (Icc ![0, 0] ![L, 1]))
    (hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Set.pi Set.univ (fun i ↦ Ioo ((![0, 0] : Fin 2 → ℝ) i)
      ((![L, 1] : Fin 2 → ℝ) i)),
      wt t x + ∑ j : Fin 2, ![svA1 wStar g HStar, svA2 g HStar] j *ᵥ Dw t x (Pi.single j 1) +
        svB k l *ᵥ w t x = 0)
    (hbc1 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (w t ![0, y]) 0) ^ 2 = α * (svCharToPrim (-1) 0 (w t ![0, y]) 2) ^ 2)
    (hbc1_coup : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim (-1) 0 (w t ![0, y]) 1) ^ 2 =
        γ * (svCharToPrim 0 (-1) (w t ![(L / 3) * (y + 1), 0]) 2) ^ 2)
    (hbc2_wall : ∀ t ∈ Ioi (0 : ℝ),
      ∀ x ∈ Ico (0 : ℝ) (L / 3) ∪ Ioc (2 * L / 3) L, w t ![x, 0] 2 = 0)
    (hbc2_spill : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Icc (L / 3) (2 * L / 3),
      (svCharToPrim 0 (-1) (w t ![x, 0]) 0) ^ 2 = ε * (svCharToPrim 0 (-1) (w t ![x, 0]) 2) ^ 2)
    (hbc3 : ∀ t ∈ Ioi (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1,
      (svCharToPrim 1 0 (w t ![L, y]) 0) ^ 2 = β * (svCharToPrim 1 0 (w t ![L, y]) 2) ^ 2)
    (hbc4 : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) L, w t ![x, 1] 2 = 0) :
    ∀ t ≥ 0,
      lyapunovL1 (Icc ![0, 0] ![L, 1]) (sscLinearPotential ![-1, 0] (2 * L)) w t ≤
        lyapunovL1 (Icc ![0, 0] ![L, 1]) (sscLinearPotential ![-1, 0] (2 * L)) w 0 *
          Real.exp (-(C / (2 * L)) * t) := by
  have hab : (![0, 0] : Fin 2 → ℝ) ≤ ![L, 1] := by
    intro j; fin_cases j <;> simp [le_of_lt hL]
  have hzero_mat : (Matrix.of fun (_i _j : Fin 3) ↦ (0 : ℝ)) = 0 := by ext i j; rfl
  have hvec : (fun _x : Fin 2 → ℝ ↦ (![-1 / (2 * L), 0] : Fin 2 → ℝ)) =
      fun _x j ↦ (![-1, 0] : Fin 2 → ℝ) j / (2 * L) := by
    ext _x j; fin_cases j <;> simp
  have hLMI : IsModifiedLMIFeasible
      (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar])
      (fun _ ↦ lmiRemainder
        (fun _k : Fin 2 ↦ Matrix.of fun (_i _j : Fin 3) ↦
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single _k 1))
        (svB k l))
      (fun _x j ↦ sscLinearPotentialFDeriv ![-1, 0] (2 * L) (Pi.single j 1))
      (Icc ![0, 0] ![L, 1]) (C / (2 * L)) := by
    simpa only [zero_apply, hzero_mat, sscLinearPotentialFDeriv_single, ← hvec] using
      sv_modifiedLMI_feasible (l := l) hg hH hk hL hC_pos hC_le (Icc ![0, 0] ![L, 1])
  have hAsymm : ∀ x ∈ Icc (![0, 0] : Fin 2 → ℝ) ![L, 1],
      ∀ j : Fin 2, ((![svA1 wStar g HStar, svA2 g HStar] j)).IsSymm := by
    intro _ _ j; fin_cases j
    · exact svA1_isSymm wStar g HStar
    · exact svA2_isSymm g HStar
  have hμ_cont : ContinuousOn (sscLinearPotential ![-1, 0] (2 * L)) (Icc ![0, 0] ![L, 1]) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasFDerivAt_sscLinearPotential ![-1, 0] (2 * L) x).continuousAt).continuousOn
  have hdiv_int' : ∀ t ∈ Ioi (0 : ℝ),
      IntegrableOn (fun x ↦ ∑ j : Fin 2,
        (2 * (w t x ⬝ᵥ (![svA1 wStar g HStar, svA2 g HStar] j *ᵥ Dw t x (Pi.single j 1))) +
          w t x ⬝ᵥ (Matrix.of (fun (_i _j : Fin 3) ↦
              (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (Pi.single j 1)) *ᵥ w t x) +
          sscLinearPotentialFDeriv ![-1, 0] (2 * L) (Pi.single j 1) *
            (w t x ⬝ᵥ (![svA1 wStar g HStar, svA2 g HStar] j *ᵥ w t x))) *
          Real.exp (sscLinearPotential ![-1, 0] (2 * L) x)) (Icc ![0, 0] ![L, 1]) := by
    intro t ht
    simpa only [zero_apply, hzero_mat, zero_mulVec, dotProduct_zero, add_zero] using hdiv_int t ht
  have hbc : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ TauCeti.boxBoundarySum ![0, 0] ![L, 1]
        (energyFlux (fun _ ↦ ![svA1 wStar g HStar, svA2 g HStar])
          (sscLinearPotential ![-1, 0] (2 * L)) (w t)) := by
    intro t ht
    rw [← svBoundarySum_eq_boxBoundarySum (le_of_lt hL)]
    have hwt_cont : ContinuousOn (w t) (Icc ![0, 0] ![L, 1]) :=
      hw_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx ↦ ⟨le_of_lt ht, hx⟩)
    have hnn := svBoundarySum_nonneg_weightHT hw hsub hL hα_le hβ_le hε_le hγ_nonneg hγ_le
      hwt_cont (hbc1 t ht) (hbc1_coup t ht) (hbc2_wall t ht) (hbc2_spill t ht)
      (hbc3 t ht) (hbc4 t ht)
    simpa only [svWeightHT_eq_exp_sscLinearPotential] using hnn
  exact lyapunovL1_exp_decay_box (DA := fun _ _ _ _ ↦ 0)
    (Dμ := fun _ ↦ sscLinearPotentialFDeriv ![-1, 0] (2 * L)) hab hLMI hAsymm
    (fun _ _ _ ↦ continuousOn_const)
    (fun x _ j i₁ i₂ ↦ hasFDerivAt_const ((![svA1 wStar g HStar, svA2 g HStar] j) i₁ i₂) x)
    hμ_cont (fun x _ ↦ hasFDerivAt_sscLinearPotential ![-1, 0] (2 * L) x)
    hw_cont hw_x hw_t hdiv_int' hpde hbc

end FeedbackControls

end Papers.arxiv_2401_14137
