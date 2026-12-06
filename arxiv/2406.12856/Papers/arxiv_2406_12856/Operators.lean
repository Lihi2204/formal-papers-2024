module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import Mathlib.Topology.ContinuousMap.Interval
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Polluted Lake Spaces, Compartmental Network, and Fractal-Fractional Mittag-Leffler Operators

Formalizes the Banach state and path spaces, the three-lake compartmental flow network, and the
fractal-fractional Atangana–Baleanu (Mittag-Leffler kernel) differential and integral operators
from Kanwal, Hussain, Avcı, Etemad, Rezapour, and Torres (*Dynamics of a Model of Polluted
Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms*,
`arXiv:2406.12856`).

## Main declarations

- **State and path spaces** (Section 3, Eq. (11)):
  - `LakeState`, `lakeVec`, `LakePath`,
    `ScalarPath`, `lakePath`, `lakePathComp`, together
    with norm formulas (`norm_lakeState`, `norm_lakeVec`,
    `Papers.arxiv_2406_12856.norm_lakePathComp_le`, `Papers.arxiv_2406_12856.norm_lakePath_le_sum`).
- **Compartmental lake network** (Sections 2–4 and 8, Eqs. (8), (12), (21), and Biazar et al.):
  - `Papers.arxiv_2406_12856.LakeNetwork`, `Papers.arxiv_2406_12856.LakeNetwork.balance₃`,
    `Papers.arxiv_2406_12856.LakeNetwork.lip₁`, `Papers.arxiv_2406_12856.LakeNetwork.lip₂`,
    `Papers.arxiv_2406_12856.LakeNetwork.lip₃`, `Papers.arxiv_2406_12856.LakeNetwork.lip`,
    `Papers.arxiv_2406_12856.LakeNetwork.rhs₁`, `Papers.arxiv_2406_12856.LakeNetwork.rhs₂`,
    `Papers.arxiv_2406_12856.LakeNetwork.rhs₃`, `Papers.arxiv_2406_12856.LakeNetwork.rhs`,
    `LakeNetwork.rhs₁_add_rhs₂_add_rhs₃`, `biazarLakeNetwork`,
    `Papers.arxiv_2406_12856.biazarLakeNetwork_max_lip`.
- **Fractal-fractional Mittag-Leffler operators** (Sections 2–3, Eqs. (6), (7), (9)–(13), (14),
  (16), (18)):
  - `abConst`, `fractalDeriv`, `HasFractalDerivAt`,
    `ffmlKernel`, `abrDeriv`, `ffmlDeriv`,
    `Papers.arxiv_2406_12856.abrDeriv_eq_smul_ffmlDeriv`, `Papers.arxiv_2406_12856.ffmlIntegral`,
    `intervalIntegrable_rpow_mul_sub_rpow`, `intervalIntegrable_ffml`,
    `Papers.arxiv_2406_12856.integral_rpow_mul_sub_rpow_eq_gamma`,
    `Papers.arxiv_2406_12856.integral_rpow_mul_sub_rpow_eq_gamma_of_nonneg`,
    `Papers.arxiv_2406_12856.continuousOn_ffmlIntegral`, `Papers.arxiv_2406_12856.ffmlCoeff`,
    `Papers.arxiv_2406_12856.norm_ffmlIntegral_le_ffmlCoeff`, `Papers.arxiv_2406_12856.ffmlRaw`,
    `Papers.arxiv_2406_12856.ffmlMap`, `Papers.arxiv_2406_12856.lipschitzWith_ffmlMap`,
    `Papers.arxiv_2406_12856.continuous_ffmlMap`.
- **Domain-boundary counterexamples**:
  - `Papers.arxiv_2406_12856.not_continuousOn_ffmlRaw_biazar`,
    `Papers.arxiv_2406_12856.ffmlIntegral_half_gt_ffmlCoeff`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`,
  Sections 2–3 and 8.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### State and Function Spaces -/

/-- Three-lake pollutant state vector equipped with the $\ell^1$ norm
$\|(L_1, L_2, L_3)\|_1 = |L_1| + |L_2| + |L_3|$. -/
abbrev LakeState := PiLp 1 (fun _ : Fin 3 ↦ ℝ)

/-- Construct a `LakeState` from its three lake components $(a, b, c)$. -/
@[expose] def lakeVec (a b c : ℝ) : LakeState :=
  (WithLp.equiv 1 (Fin 3 → ℝ)).symm ![a, b, c]

/-- Definitional unfolding of `PollutedLake.lakeVec`. -/
lemma lakeVec_def (a b c : ℝ) :
    lakeVec a b c = (WithLp.equiv 1 (Fin 3 → ℝ)).symm ![a, b, c] := rfl

@[simp, grind =] theorem lakeVec_zero (a b c : ℝ) : lakeVec a b c 0 = a := rfl
@[simp, grind =] theorem lakeVec_one (a b c : ℝ) : lakeVec a b c 1 = b := rfl
@[simp, grind =] theorem lakeVec_two (a b c : ℝ) : lakeVec a b c 2 = c := rfl

@[simp, grind =] theorem lakeVec_zero_zero_zero : lakeVec 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Eta-expansion for a `LakeState` vector in terms of its three coordinates. -/
theorem lakeVec_eta (x : LakeState) : lakeVec (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem lakeVec_neg (a b c : ℝ) : -lakeVec a b c = lakeVec (-a) (-b) (-c) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem lakeVec_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    lakeVec a₁ b₁ c₁ + lakeVec a₂ b₂ c₂ = lakeVec (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem lakeVec_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    lakeVec a₁ b₁ c₁ - lakeVec a₂ b₂ c₂ = lakeVec (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem lakeVec_smul (r a b c : ℝ) :
    r • lakeVec a b c = lakeVec (r * a) (r * b) (r * c) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise equality characterization for `PollutedLake.lakeVec`. -/
theorem lakeVec_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    lakeVec a₁ b₁ c₁ = lakeVec a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg (fun v : LakeState ↦ v 0) h
    · simpa using congrArg (fun v : LakeState ↦ v 1) h
    · simpa using congrArg (fun v : LakeState ↦ v 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Explicit $\ell^1$ norm formula for `PollutedLake.LakeState`:
$\|x\| = |x_0| + |x_1| + |x_2|$. -/
theorem norm_lakeState (x : LakeState) : ‖x‖ = |x 0| + |x 1| + |x 2| := by
  rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, add_assoc]

/-- Explicit $\ell^1$ norm formula for `PollutedLake.lakeVec`:
$\|\mathrm{lakeVec}(a, b, c)\| = |a| + |b| + |c|$. -/
theorem norm_lakeVec (a b c : ℝ) : ‖lakeVec a b c‖ = |a| + |b| + |c| := by
  rw [norm_lakeState, lakeVec_zero, lakeVec_one, lakeVec_two]

/-- Each coordinate of a `LakeState` is bounded in absolute value by the $\ell^1$ norm. -/
theorem abs_apply_le_norm_lakeState (x : LakeState) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- Joint continuity of `PollutedLake.lakeVec` on $\mathbb{R}^3$. -/
@[fun_prop] theorem continuous_lakeVec :
    Continuous fun p : ℝ × ℝ × ℝ ↦ lakeVec p.1 p.2.1 p.2.2 := by
  refine (PiLp.continuous_toLp 1 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- Composition rule for continuity of `PollutedLake.lakeVec`-valued functions. -/
@[fun_prop] theorem Continuous.lakeVec {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ lakeVec (f x) (g x) (h x) :=
  continuous_lakeVec.comp (hf.prodMk (hg.prodMk hh))

/-- Composition rule for `ContinuousOn` of `PollutedLake.lakeVec`-valued functions. -/
@[fun_prop] theorem ContinuousOn.lakeVec {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g h : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun x ↦ lakeVec (f x) (g x) (h x)) s :=
  continuous_lakeVec.comp_continuousOn (hf.prodMk (hg.prodMk hh))

/-- Banach space $\mathbb{X} = C([0, S], \mathbb{R}^3)$ of continuous three-lake pollutant
trajectories on $[0, S]$ equipped with the supremum norm. -/
abbrev LakePath (S : ℝ) := C(Set.Icc (0 : ℝ) S, LakeState)

/-- Banach space $\mathbb{C} = C([0, S], \mathbb{R})$ of continuous scalar trajectories on
$[0, S]$ equipped with the supremum norm. -/
abbrev ScalarPath (S : ℝ) := C(Set.Icc (0 : ℝ) S, ℝ)

/-- Assemble a `LakePath S` from three component `ScalarPath S` trajectories. -/
@[expose] def lakePath {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) : LakePath S :=
  ⟨fun s ↦ lakeVec (L₁ s) (L₂ s) (L₃ s),
    Continuous.lakeVec L₁.continuous L₂.continuous L₃.continuous⟩

/-- Project a `LakePath S` onto its $i$-th scalar lake component. -/
@[expose] def lakePathComp {S : ℝ} (K : LakePath S) (i : Fin 3) : ScalarPath S :=
  ⟨fun s ↦ K s i, ((continuous_apply i).comp (PiLp.continuous_ofLp 1 _)).comp K.continuous⟩

/-- Definitional unfolding of `PollutedLake.lakePath`. -/
lemma lakePath_def {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    lakePath L₁ L₂ L₃ =
      ⟨fun s ↦ lakeVec (L₁ s) (L₂ s) (L₃ s),
        Continuous.lakeVec L₁.continuous L₂.continuous L₃.continuous⟩ := rfl

/-- Definitional unfolding of `PollutedLake.lakePathComp`. -/
lemma lakePathComp_def {S : ℝ} (K : LakePath S) (i : Fin 3) :
    lakePathComp K i =
      ⟨fun s ↦ K s i, ((continuous_apply i).comp (PiLp.continuous_ofLp 1 _)).comp K.continuous⟩ :=
  rfl

@[simp, grind =] theorem lakePath_apply {S : ℝ} (L₁ L₂ L₃ : ScalarPath S)
    (s : Set.Icc (0 : ℝ) S) :
    lakePath L₁ L₂ L₃ s = lakeVec (L₁ s) (L₂ s) (L₃ s) := rfl

@[simp, grind =] theorem lakePathComp_apply {S : ℝ} (K : LakePath S) (i : Fin 3)
    (s : Set.Icc (0 : ℝ) S) :
    lakePathComp K i s = K s i := rfl

/-- Eta-expansion for `PollutedLake.LakePath` in terms of its three scalar projections. -/
theorem lakePath_eta {S : ℝ} (K : LakePath S) :
    lakePath (lakePathComp K 0) (lakePathComp K 1) (lakePathComp K 2) = K := by
  ext s i; fin_cases i <;> rfl

@[simp] theorem lakePathComp_lakePath_zero {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    lakePathComp (lakePath L₁ L₂ L₃) 0 = L₁ := by ext s; rfl

@[simp] theorem lakePathComp_lakePath_one {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    lakePathComp (lakePath L₁ L₂ L₃) 1 = L₂ := by ext s; rfl

@[simp] theorem lakePathComp_lakePath_two {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    lakePathComp (lakePath L₁ L₂ L₃) 2 = L₃ := by ext s; rfl

@[simp] theorem lakePath_zero_eq {S : ℝ} : lakePath (0 : ScalarPath S) 0 0 = 0 := by
  ext s i; fin_cases i <;> rfl

@[simp] theorem lakePath_neg {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    -lakePath L₁ L₂ L₃ = lakePath (-L₁) (-L₂) (-L₃) := by ext s i; fin_cases i <;> rfl

@[simp] theorem lakePath_add {S : ℝ} (L₁ L₂ L₃ M₁ M₂ M₃ : ScalarPath S) :
    lakePath L₁ L₂ L₃ + lakePath M₁ M₂ M₃ = lakePath (L₁ + M₁) (L₂ + M₂) (L₃ + M₃) := by
  ext s i; fin_cases i <;> rfl

@[simp] theorem lakePath_sub {S : ℝ} (L₁ L₂ L₃ M₁ M₂ M₃ : ScalarPath S) :
    lakePath L₁ L₂ L₃ - lakePath M₁ M₂ M₃ = lakePath (L₁ - M₁) (L₂ - M₂) (L₃ - M₃) := by
  ext s i; fin_cases i <;> rfl

@[simp] theorem lakePath_smul {S : ℝ} (r : ℝ) (L₁ L₂ L₃ : ScalarPath S) :
    r • lakePath L₁ L₂ L₃ = lakePath (r • L₁) (r • L₂) (r • L₃) := by
  ext s i; fin_cases i <;> rfl

@[simp] theorem lakePathComp_zero {S : ℝ} (i : Fin 3) :
    lakePathComp (0 : LakePath S) i = 0 := by ext s; rfl

@[simp] theorem lakePathComp_neg {S : ℝ} (K : LakePath S) (i : Fin 3) :
    lakePathComp (-K) i = -lakePathComp K i := by ext s; rfl

@[simp] theorem lakePathComp_add {S : ℝ} (K₁ K₂ : LakePath S) (i : Fin 3) :
    lakePathComp (K₁ + K₂) i = lakePathComp K₁ i + lakePathComp K₂ i := by ext s; rfl

@[simp] theorem lakePathComp_sub {S : ℝ} (K₁ K₂ : LakePath S) (i : Fin 3) :
    lakePathComp (K₁ - K₂) i = lakePathComp K₁ i - lakePathComp K₂ i := by ext s; rfl

@[simp] theorem lakePathComp_smul {S : ℝ} (r : ℝ) (K : LakePath S) (i : Fin 3) :
    lakePathComp (r • K) i = r • lakePathComp K i := by ext s; rfl

/-- Pointwise state norm is bounded by the supremum path norm. -/
theorem norm_lakePath_apply_le {S : ℝ} (K : LakePath S) (s : Set.Icc (0 : ℝ) S) :
    ‖K s‖ ≤ ‖K‖ :=
  ContinuousMap.norm_coe_le_norm K s

/-- Each scalar component path norm is bounded by the full `LakePath` norm. -/
theorem norm_lakePathComp_le {S : ℝ} (K : LakePath S) (i : Fin 3) :
    ‖lakePathComp K i‖ ≤ ‖K‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg K)]
  intro s
  rw [lakePathComp_apply, Real.norm_eq_abs]
  exact (abs_apply_le_norm_lakeState (K s) i).trans (norm_lakePath_apply_le K s)

/-- The $\mathbb{X}$-norm of an assembled `LakePath` is bounded by the sum of component norms. -/
theorem norm_lakePath_le_sum {S : ℝ} (L₁ L₂ L₃ : ScalarPath S) :
    ‖lakePath L₁ L₂ L₃‖ ≤ ‖L₁‖ + ‖L₂‖ + ‖L₃‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  rw [lakePath_apply, norm_lakeVec]
  exact add_le_add (add_le_add (L₁.norm_coe_le_norm s) (L₂.norm_coe_le_norm s))
    (L₃.norm_coe_le_norm s)

/-! ### Compartmental Lake Network and Right-Hand Sides -/

/-- Three-lake compartmental hydrological network parameters, with positive volumes
$V_1, V_2, V_3 > 0$, nonnegative inter-lake flow rates $F_{ij} \ge 0$, and steady
volume-conservation flow balances at Lakes 1 and 2. -/
@[ext]
structure LakeNetwork where
  /-- Volume $V_1$ of Lake 1. -/
  vol₁ : ℝ
  /-- Volume $V_2$ of Lake 2. -/
  vol₂ : ℝ
  /-- Volume $V_3$ of Lake 3. -/
  vol₃ : ℝ
  /-- Positivity of Lake 1 volume ($V_1 > 0$). -/
  vol₁_pos : 0 < vol₁
  /-- Positivity of Lake 2 volume ($V_2 > 0$). -/
  vol₂_pos : 0 < vol₂
  /-- Positivity of Lake 3 volume ($V_3 > 0$). -/
  vol₃_pos : 0 < vol₃
  /-- Flow rate $F_{13}$ from Lake 3 into Lake 1. -/
  flow₁₃ : ℝ
  /-- Flow rate $F_{21}$ from Lake 1 into Lake 2. -/
  flow₂₁ : ℝ
  /-- Flow rate $F_{31}$ from Lake 1 into Lake 3. -/
  flow₃₁ : ℝ
  /-- Flow rate $F_{32}$ from Lake 2 into Lake 3. -/
  flow₃₂ : ℝ
  /-- Nonnegativity of $F_{13}$. -/
  flow₁₃_nonneg : 0 ≤ flow₁₃
  /-- Nonnegativity of $F_{21}$. -/
  flow₂₁_nonneg : 0 ≤ flow₂₁
  /-- Nonnegativity of $F_{31}$. -/
  flow₃₁_nonneg : 0 ≤ flow₃₁
  /-- Nonnegativity of $F_{32}$. -/
  flow₃₂_nonneg : 0 ≤ flow₃₂
  /-- Flow balance at Lake 1: $F_{13} = F_{31} + F_{21}$. -/
  balance₁ : flow₁₃ = flow₃₁ + flow₂₁
  /-- Flow balance at Lake 2: $F_{21} = F_{32}$. -/
  balance₂ : flow₂₁ = flow₃₂

namespace LakeNetwork

/-- Derived flow balance at Lake 3: $F_{32} + F_{31} = F_{13}$. -/
theorem balance₃ (N : LakeNetwork) : N.flow₃₂ + N.flow₃₁ = N.flow₁₃ := by
  linarith [N.balance₁, N.balance₂]

/-- Componentwise Lipschitz constant $\alpha_1 = (F_{31} + F_{21}) / V_1$. -/
@[expose] noncomputable def lip₁ (N : LakeNetwork) : ℝ := (N.flow₃₁ + N.flow₂₁) / N.vol₁

/-- Componentwise Lipschitz constant $\alpha_2 = F_{32} / V_2$. -/
@[expose] noncomputable def lip₂ (N : LakeNetwork) : ℝ := N.flow₃₂ / N.vol₂

/-- Componentwise Lipschitz constant $\alpha_3 = F_{13} / V_3$. -/
@[expose] noncomputable def lip₃ (N : LakeNetwork) : ℝ := N.flow₁₃ / N.vol₃

/-- Indexed Lipschitz constant $\alpha_j$ for $j \in \{1, 2, 3\}$ (`Fin 3`). -/
@[expose] noncomputable def lip (N : LakeNetwork) (j : Fin 3) : ℝ :=
  match j with | 0 => N.lip₁ | 1 => N.lip₂ | 2 => N.lip₃

/-- Definitional unfolding of `LakeNetwork.lip₁`. -/
lemma lip₁_def (N : LakeNetwork) : N.lip₁ = (N.flow₃₁ + N.flow₂₁) / N.vol₁ := rfl

/-- Definitional unfolding of `LakeNetwork.lip₂`. -/
lemma lip₂_def (N : LakeNetwork) : N.lip₂ = N.flow₃₂ / N.vol₂ := rfl

/-- Definitional unfolding of `LakeNetwork.lip₃`. -/
lemma lip₃_def (N : LakeNetwork) : N.lip₃ = N.flow₁₃ / N.vol₃ := rfl

/-- Definitional unfolding of `LakeNetwork.lip`. -/
lemma lip_def (N : LakeNetwork) (j : Fin 3) :
    N.lip j = match j with | 0 => N.lip₁ | 1 => N.lip₂ | 2 => N.lip₃ := rfl

@[simp, grind =] theorem lip_zero (N : LakeNetwork) : N.lip 0 = N.lip₁ := rfl
@[simp, grind =] theorem lip_one (N : LakeNetwork) : N.lip 1 = N.lip₂ := rfl
@[simp, grind =] theorem lip_two (N : LakeNetwork) : N.lip 2 = N.lip₃ := rfl

/-- Balance relation $\alpha_1 = F_{13} / V_1$. -/
theorem lip₁_eq_flow₁₃_div (N : LakeNetwork) : N.lip₁ = N.flow₁₃ / N.vol₁ := by
  rw [lip₁_def, N.balance₁]

/-- Nonnegativity of $\alpha_1$. -/
theorem lip₁_nonneg (N : LakeNetwork) : 0 ≤ N.lip₁ :=
  div_nonneg (add_nonneg N.flow₃₁_nonneg N.flow₂₁_nonneg) N.vol₁_pos.le

/-- Nonnegativity of $\alpha_2$. -/
theorem lip₂_nonneg (N : LakeNetwork) : 0 ≤ N.lip₂ :=
  div_nonneg N.flow₃₂_nonneg N.vol₂_pos.le

/-- Nonnegativity of $\alpha_3$. -/
theorem lip₃_nonneg (N : LakeNetwork) : 0 ≤ N.lip₃ :=
  div_nonneg N.flow₁₃_nonneg N.vol₃_pos.le

/-- Nonnegativity of $\alpha_j$ for every $j : \mathrm{Fin}\ 3$. -/
theorem lip_nonneg (N : LakeNetwork) (j : Fin 3) : 0 ≤ N.lip j := by
  fin_cases j <;> [exact N.lip₁_nonneg; exact N.lip₂_nonneg; exact N.lip₃_nonneg]

/-- Strict positivity of $\alpha_1$ when $F_{13} > 0$. -/
theorem lip₁_pos (N : LakeNetwork) (h : 0 < N.flow₁₃) : 0 < N.lip₁ := by
  rw [N.lip₁_eq_flow₁₃_div]; exact div_pos h N.vol₁_pos

/-- Strict positivity of $\alpha_2$ when $F_{32} > 0$. -/
theorem lip₂_pos (N : LakeNetwork) (h : 0 < N.flow₃₂) : 0 < N.lip₂ :=
  div_pos h N.vol₂_pos

/-- Strict positivity of $\alpha_3$ when $F_{13} > 0$. -/
theorem lip₃_pos (N : LakeNetwork) (h : 0 < N.flow₁₃) : 0 < N.lip₃ :=
  div_pos h N.vol₃_pos

/-- First compartmental kernel
$\mathbb{Q}_1(s, x) = \frac{F_{13}}{V_3} x_2 + c(s) - \frac{F_{31}}{V_1} x_0 -
\frac{F_{21}}{V_1} x_0$. -/
@[expose] noncomputable def rhs₁ (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) : ℝ :=
  N.flow₁₃ / N.vol₃ * x 2 + c s - N.flow₃₁ / N.vol₁ * x 0 - N.flow₂₁ / N.vol₁ * x 0

/-- Second compartmental kernel
$\mathbb{Q}_2(x) = \frac{F_{21}}{V_1} x_0 - \frac{F_{32}}{V_2} x_1$. -/
@[expose] noncomputable def rhs₂ (N : LakeNetwork) (x : LakeState) : ℝ :=
  N.flow₂₁ / N.vol₁ * x 0 - N.flow₃₂ / N.vol₂ * x 1

/-- Third compartmental kernel
$\mathbb{Q}_3(x) = \frac{F_{31}}{V_1} x_0 + \frac{F_{32}}{V_2} x_1 - \frac{F_{13}}{V_3} x_2$. -/
@[expose] noncomputable def rhs₃ (N : LakeNetwork) (x : LakeState) : ℝ :=
  N.flow₃₁ / N.vol₁ * x 0 + N.flow₃₂ / N.vol₂ * x 1 - N.flow₁₃ / N.vol₃ * x 2

/-- Vector-valued compartmental right-hand side $\mathbb{Q}(s, x)$. -/
@[expose]
noncomputable def rhs (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) : LakeState :=
  lakeVec (N.rhs₁ c s x) (N.rhs₂ x) (N.rhs₃ x)

/-- Definitional unfolding of `LakeNetwork.rhs₁`. -/
lemma rhs₁_def (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs₁ c s x =
      N.flow₁₃ / N.vol₃ * x 2 + c s - N.flow₃₁ / N.vol₁ * x 0 - N.flow₂₁ / N.vol₁ * x 0 := rfl

/-- Definitional unfolding of `LakeNetwork.rhs₂`. -/
lemma rhs₂_def (N : LakeNetwork) (x : LakeState) :
    N.rhs₂ x = N.flow₂₁ / N.vol₁ * x 0 - N.flow₃₂ / N.vol₂ * x 1 := rfl

/-- Definitional unfolding of `LakeNetwork.rhs₃`. -/
lemma rhs₃_def (N : LakeNetwork) (x : LakeState) :
    N.rhs₃ x = N.flow₃₁ / N.vol₁ * x 0 + N.flow₃₂ / N.vol₂ * x 1 - N.flow₁₃ / N.vol₃ * x 2 :=
  rfl

/-- Definitional unfolding of `LakeNetwork.rhs`. -/
lemma rhs_def (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs c s x = lakeVec (N.rhs₁ c s x) (N.rhs₂ x) (N.rhs₃ x) := rfl

@[simp, grind =] theorem rhs_zero (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs c s x 0 = N.rhs₁ c s x := rfl

@[simp, grind =] theorem rhs_one (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs c s x 1 = N.rhs₂ x := rfl

@[simp, grind =] theorem rhs_two (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs c s x 2 = N.rhs₃ x := rfl

/-- Total pollutant conservation law across the three lakes: internal flux terms cancel
identically, leaving only the external input rate $c(s)$. -/
theorem rhs₁_add_rhs₂_add_rhs₃ (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    N.rhs₁ c s x + N.rhs₂ x + N.rhs₃ x = c s := by
  rw [rhs₁_def, rhs₂_def, rhs₃_def]; ring

/-- Difference formula for $\mathbb{Q}_1$ (cancellation of external input $c(s)$). -/
theorem rhs₁_sub (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x y : LakeState) :
    N.rhs₁ c s x - N.rhs₁ c s y =
      N.flow₁₃ / N.vol₃ * (x 2 - y 2) - N.lip₁ * (x 0 - y 0) := by
  rw [rhs₁_def, rhs₁_def, lip₁_def]; ring

/-- Difference formula for $\mathbb{Q}_2$. -/
theorem rhs₂_sub (N : LakeNetwork) (x y : LakeState) :
    N.rhs₂ x - N.rhs₂ y = N.flow₂₁ / N.vol₁ * (x 0 - y 0) - N.lip₂ * (x 1 - y 1) := by
  rw [rhs₂_def, rhs₂_def, lip₂_def]; ring

/-- Difference formula for $\mathbb{Q}_3$. -/
theorem rhs₃_sub (N : LakeNetwork) (x y : LakeState) :
    N.rhs₃ x - N.rhs₃ y =
      N.flow₃₁ / N.vol₁ * (x 0 - y 0) + N.flow₃₂ / N.vol₂ * (x 1 - y 1) -
        N.lip₃ * (x 2 - y 2) := by
  rw [rhs₃_def, rhs₃_def, lip₃_def]; ring

/-- Componentwise Lipschitz estimate for $\mathbb{Q}_1$ with $x_2 = y_2$. -/
theorem abs_rhs₁_sub_of_eq (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) {x y : LakeState}
    (h₂ : x 2 = y 2) : |N.rhs₁ c s x - N.rhs₁ c s y| ≤ N.lip₁ * |x 0 - y 0| := by
  rw [N.rhs₁_sub c s x y, h₂, sub_self, mul_zero, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg N.lip₁_nonneg]

/-- Componentwise Lipschitz estimate for $\mathbb{Q}_2$ with $x_0 = y_0$. -/
theorem abs_rhs₂_sub_of_eq (N : LakeNetwork) {x y : LakeState} (h₀ : x 0 = y 0) :
    |N.rhs₂ x - N.rhs₂ y| ≤ N.lip₂ * |x 1 - y 1| := by
  rw [N.rhs₂_sub x y, h₀, sub_self, mul_zero, zero_sub, abs_neg, abs_mul,
    abs_of_nonneg N.lip₂_nonneg]

/-- Componentwise Lipschitz estimate for $\mathbb{Q}_3$ with $x_0 = y_0$ and $x_1 = y_1$. -/
theorem abs_rhs₃_sub_of_eq (N : LakeNetwork) {x y : LakeState}
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : |N.rhs₃ x - N.rhs₃ y| ≤ N.lip₃ * |x 2 - y 2| := by
  rw [N.rhs₃_sub x y, h₀, h₁]
  simp [abs_mul, abs_of_nonneg N.lip₃_nonneg]

/-- Full $\ell^1$ vector Lipschitz bound for $\mathbb{Q}(s, \cdot)$ on `LakeState`:
$\|\mathbb{Q}(s, x) - \mathbb{Q}(s, y)\|_1 \le
2 \max(\alpha_1, \alpha_2, \alpha_3) \|x - y\|_1$. -/
theorem norm_rhs_sub_le (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x y : LakeState) :
    ‖N.rhs c s x - N.rhs c s y‖ ≤ 2 * max (max N.lip₁ N.lip₂) N.lip₃ * ‖x - y‖ := by
  have h1 : |N.rhs₁ c s x - N.rhs₁ c s y| ≤
      N.lip₃ * |x 2 - y 2| + N.lip₁ * |x 0 - y 0| := by
    rw [N.rhs₁_sub, ← lip₃_def]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg N.lip₃_nonneg, abs_of_nonneg N.lip₁_nonneg])
  have h2 : |N.rhs₂ x - N.rhs₂ y| ≤
      N.flow₂₁ / N.vol₁ * |x 0 - y 0| + N.lip₂ * |x 1 - y 1| := by
    rw [N.rhs₂_sub]
    exact (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg N.flow₂₁_nonneg N.vol₁_pos.le),
        abs_of_nonneg N.lip₂_nonneg])
  have h3 : |N.rhs₃ x - N.rhs₃ y| ≤
      N.flow₃₁ / N.vol₁ * |x 0 - y 0| + N.lip₂ * |x 1 - y 1| + N.lip₃ * |x 2 - y 2| := by
    rw [N.rhs₃_sub, ← lip₂_def]
    calc |N.flow₃₁ / N.vol₁ * (x 0 - y 0) + N.flow₃₂ / N.vol₂ * (x 1 - y 1) -
          N.lip₃ * (x 2 - y 2)|
        ≤ |N.flow₃₁ / N.vol₁ * (x 0 - y 0) + N.flow₃₂ / N.vol₂ * (x 1 - y 1)| +
            |N.lip₃ * (x 2 - y 2)| := abs_sub _ _
      _ ≤ (|N.flow₃₁ / N.vol₁ * (x 0 - y 0)| + |N.flow₃₂ / N.vol₂ * (x 1 - y 1)|) +
            |N.lip₃ * (x 2 - y 2)| := by gcongr; exact abs_add_le _ _
      _ = N.flow₃₁ / N.vol₁ * |x 0 - y 0| + N.flow₃₂ / N.vol₂ * |x 1 - y 1| +
            N.lip₃ * |x 2 - y 2| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (div_nonneg N.flow₃₁_nonneg N.vol₁_pos.le),
            abs_of_nonneg (div_nonneg N.flow₃₂_nonneg N.vol₂_pos.le),
            abs_of_nonneg N.lip₃_nonneg]
  have hsum_abs : (N.lip₁ + N.flow₂₁ / N.vol₁ + N.flow₃₁ / N.vol₁) * |x 0 - y 0| =
      2 * N.lip₁ * |x 0 - y 0| := by
    rw [lip₁_def]; ring
  let L : ℝ := max (max N.lip₁ N.lip₂) N.lip₃
  have hL1 : N.lip₁ ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL2 : N.lip₂ ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL3 : N.lip₃ ≤ L := le_max_right _ _
  rw [rhs_def, rhs_def, lakeVec_sub, norm_lakeVec, norm_lakeState]
  simp only [PiLp.sub_apply]
  calc |N.rhs₁ c s x - N.rhs₁ c s y| + |N.rhs₂ x - N.rhs₂ y| + |N.rhs₃ x - N.rhs₃ y|
      ≤ 2 * N.lip₁ * |x 0 - y 0| + 2 * N.lip₂ * |x 1 - y 1| + 2 * N.lip₃ * |x 2 - y 2| := by
        linarith [h1, h2, h3, hsum_abs]
    _ ≤ 2 * L * |x 0 - y 0| + 2 * L * |x 1 - y 1| + 2 * L * |x 2 - y 2| := by gcongr
    _ = 2 * L * (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2|) := by ring

/-- Linear growth bound for $\mathbb{Q}(s, x)$ on `LakeState`. -/
theorem norm_rhs_le (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (x : LakeState) :
    ‖N.rhs c s x‖ ≤ |c s| + 2 * max (max N.lip₁ N.lip₂) N.lip₃ * ‖x‖ := by
  have h0 : N.rhs c s 0 = lakeVec (c s) 0 0 := by
    ext i; fin_cases i <;> simp [rhs₁_def, rhs₂_def, rhs₃_def]
  calc ‖N.rhs c s x‖ = ‖(N.rhs c s x - N.rhs c s 0) + N.rhs c s 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖N.rhs c s x - N.rhs c s 0‖ + ‖N.rhs c s 0‖ := norm_add_le _ _
    _ ≤ 2 * max (max N.lip₁ N.lip₂) N.lip₃ * ‖x - 0‖ + (|c s| + |0| + |0|) := by
        gcongr
        · exact N.norm_rhs_sub_le c s x 0
        · rw [h0, norm_lakeVec]
    _ = |c s| + 2 * max (max N.lip₁ N.lip₂) N.lip₃ * ‖x‖ := by simp [add_comm]

/-- Joint continuity of `N.rhs c` on $A \times \mathrm{LakeState}$ for `ContinuousOn c A`. -/
theorem continuousOn_rhs (N : LakeNetwork) {c : ℝ → ℝ} {A : Set ℝ} (hc : ContinuousOn c A) :
    ContinuousOn (fun p : ℝ × LakeState ↦ N.rhs c p.1 p.2) (A ×ˢ Set.univ) := by
  have hc0 : Continuous fun x : LakeState ↦ x 0 :=
    (continuous_apply (0 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)
  have hc1 : Continuous fun x : LakeState ↦ x 1 :=
    (continuous_apply (1 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)
  have hc2 : Continuous fun x : LakeState ↦ x 2 :=
    (continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)
  have h1 : ContinuousOn
      (fun p : ℝ × LakeState ↦
        (N.flow₁₃ / N.vol₃ * p.2 2 - N.flow₃₁ / N.vol₁ * p.2 0 -
          N.flow₂₁ / N.vol₁ * p.2 0) + c p.1)
      (A ×ˢ Set.univ) :=
    (((continuous_const.mul hc2).sub (continuous_const.mul hc0)).sub
      (continuous_const.mul hc0)).comp continuous_snd |>.continuousOn.add
      (hc.comp continuousOn_fst fun _ hp ↦ hp.1)
  have h1' : ContinuousOn (fun p : ℝ × LakeState ↦ N.rhs₁ c p.1 p.2) (A ×ˢ Set.univ) :=
    h1.congr fun p _ ↦ by rw [rhs₁_def]; ring
  have h2 : ContinuousOn (fun p : ℝ × LakeState ↦ N.rhs₂ p.2) (A ×ˢ Set.univ) :=
    ((continuous_const.mul hc0).sub (continuous_const.mul hc1)).comp continuous_snd
      |>.continuousOn
  have h3 : ContinuousOn (fun p : ℝ × LakeState ↦ N.rhs₃ p.2) (A ×ˢ Set.univ) :=
    (((continuous_const.mul hc0).add (continuous_const.mul hc1)).sub
      (continuous_const.mul hc2)).comp continuous_snd |>.continuousOn
  exact ContinuousOn.lakeVec h1' h2 h3

/-- Continuity on $[0, S]$ of $w \mapsto \mathbb{Q}(w, K(\mathrm{proj}_{[0,S]} w))$ for any
`K : LakePath S`. -/
theorem continuousOn_rhs_comp (N : LakeNetwork) {c : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K : LakePath S) :
    ContinuousOn (fun w : ℝ ↦ N.rhs c w (K (Set.projIcc 0 S hS w))) (Set.Icc 0 S) := by
  have hK : Continuous fun w : ℝ ↦ K (Set.projIcc 0 S hS w) := K.continuous.comp continuous_projIcc
  have hc0 : Continuous fun w : ℝ ↦ K (Set.projIcc 0 S hS w) 0 :=
    ((continuous_apply (0 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)).comp hK
  have hc1 : Continuous fun w : ℝ ↦ K (Set.projIcc 0 S hS w) 1 :=
    ((continuous_apply (1 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)).comp hK
  have hc2 : Continuous fun w : ℝ ↦ K (Set.projIcc 0 S hS w) 2 :=
    ((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 1 _)).comp hK
  refine ContinuousOn.lakeVec ?_ ?_ ?_
  · exact (((continuousOn_const.mul hc2.continuousOn).add hc).sub
      (continuousOn_const.mul hc0.continuousOn)).sub (continuousOn_const.mul hc0.continuousOn)
  · exact ((continuous_const.mul hc0).sub (continuous_const.mul hc1)).continuousOn
  · exact (((continuous_const.mul hc0).add (continuous_const.mul hc1)).sub
      (continuous_const.mul hc2)).continuousOn

end LakeNetwork

/-- Benchmark three-lake parameter configuration: $V_1 = 2900$, $V_2 = 850$, $V_3 = 1180$,
$F_{13} = 38$, $F_{21} = 18$, $F_{31} = 20$, $F_{32} = 18$. -/
@[expose] def biazarLakeNetwork : LakeNetwork where
  vol₁ := 2900
  vol₂ := 850
  vol₃ := 1180
  vol₁_pos := by norm_num
  vol₂_pos := by norm_num
  vol₃_pos := by norm_num
  flow₁₃ := 38
  flow₂₁ := 18
  flow₃₁ := 20
  flow₃₂ := 18
  flow₁₃_nonneg := by norm_num
  flow₂₁_nonneg := by norm_num
  flow₃₁_nonneg := by norm_num
  flow₃₂_nonneg := by norm_num
  balance₁ := by norm_num
  balance₂ := by norm_num

@[simp] theorem biazarLakeNetwork_lip₁ : biazarLakeNetwork.lip₁ = 38 / 2900 := by
  simp [LakeNetwork.lip₁_def, biazarLakeNetwork]; norm_num

@[simp] theorem biazarLakeNetwork_lip₂ : biazarLakeNetwork.lip₂ = 18 / 850 := by
  simp [LakeNetwork.lip₂_def, biazarLakeNetwork]

@[simp] theorem biazarLakeNetwork_lip₃ : biazarLakeNetwork.lip₃ = 38 / 1180 := by
  simp [LakeNetwork.lip₃_def, biazarLakeNetwork]

/-- Maximum componentwise Lipschitz constant of `biazarLakeNetwork`:
$\max(\alpha_1, \alpha_2, \alpha_3) = 38 / 1180$. -/
theorem biazarLakeNetwork_max_lip :
    max (max biazarLakeNetwork.lip₁ biazarLakeNetwork.lip₂) biazarLakeNetwork.lip₃ = 38 / 1180 := by
  simp only [biazarLakeNetwork_lip₁, biazarLakeNetwork_lip₂, biazarLakeNetwork_lip₃]
  norm_num

/-! ### Normalization Constant and Fractal-Fractional Operators -/

/-- Atangana–Baleanu normalization constant
$\mathcal{AB}(\theta) = 1 - \theta + \frac{\theta}{\Gamma(\theta)}$. -/
@[expose] noncomputable def abConst (θ : ℝ) : ℝ := 1 - θ + θ / Real.Gamma θ

/-- Definitional unfolding of `PollutedLake.abConst`. -/
lemma abConst_def (θ : ℝ) : abConst θ = 1 - θ + θ / Real.Gamma θ := rfl

@[simp, grind =] theorem abConst_zero : abConst 0 = 1 := by simp [abConst_def]
@[simp, grind =] theorem abConst_one : abConst 1 = 1 := by simp [abConst_def]

/-- Positivity of $\mathcal{AB}(\theta)$ for all $\theta \in [0, 1]$. -/
theorem abConst_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : 0 < abConst θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp
  · have hG : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hpos
    have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have h2 : 0 < θ / Real.Gamma θ := div_pos hpos hG
    rw [abConst_def]; linarith

/-- Nonvanishing of $\mathcal{AB}(\theta)$ for all $\theta \in [0, 1]$. -/
theorem abConst_ne_zero {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : abConst θ ≠ 0 :=
  (abConst_pos hθ0 hθ1).ne'

/-- Continuity of $\mathcal{AB}(\theta)$ on $(0, 1]$. -/
theorem continuousOn_abConst_Ioc : ContinuousOn abConst (Set.Ioc 0 1) := by
  have hG : ContinuousOn Real.Gamma (Set.Ioc 0 1) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono Set.Ioc_subset_Ioi_self
  refine (continuousOn_const.sub continuousOn_id).add
    (continuousOn_id.div hG fun θ hθ ↦ (Real.Gamma_pos_of_pos hθ.1).ne')

/-- Continuity of $\mathcal{AB}(\theta)$ on $[0, 1]$. -/
theorem continuousOn_abConst : ContinuousOn abConst (Set.Icc 0 1) := by
  have hIoc : ContinuousOn abConst (Set.Ioc 0 1) := continuousOn_abConst_Ioc
  intro θ hθ
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · have hG1 : ContinuousAt (fun t : ℝ ↦ Real.Gamma (t + 1)) 0 :=
      (Real.differentiableAt_Gamma (fun m hm ↦ by linarith)).continuousAt.comp
        (continuousAt_id.add continuousAt_const)
    have h0 : ContinuousAt (fun t : ℝ ↦ 1 - t + t ^ 2 / Real.Gamma (t + 1)) 0 :=
      (continuousAt_const.sub continuousAt_id).add ((continuousAt_id.pow 2).div hG1 (by simp))
    have hcongr : abConst =ᶠ[𝓝[>] 0] fun t : ℝ ↦ 1 - t + t ^ 2 / Real.Gamma (t + 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      rw [abConst_def, Real.Gamma_add_one ht0.ne']
      field_simp [ht0.ne']
    have h0' : ContinuousWithinAt abConst (Set.Ioi 0) 0 := by
      have h0w : ContinuousWithinAt (fun t : ℝ ↦ 1 - t + t ^ 2 / Real.Gamma (t + 1))
          (Set.Ioi 0) 0 := h0.continuousWithinAt
      have htend : Tendsto (fun t : ℝ ↦ 1 - t + t ^ 2 / Real.Gamma (t + 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa using h0w.tendsto
      rw [ContinuousWithinAt, abConst_zero]
      exact htend.congr' hcongr.symm
    have hset : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, hset]
    exact h0'.insert
  · have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[Set.Icc 0 1] θ := by
      rw [show Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 ∩ Set.Icc 0 1 by
        ext x; exact ⟨fun h ↦ ⟨h.1, h.1.le, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩]
      exact inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hpos)) self_mem_nhdsWithin
    exact (hIoc θ ⟨hpos, hθ.2⟩).mono_of_mem_nhdsWithin hmem

section FractalOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma uniqueDiffWithinAt_Ioi_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    UniqueDiffWithinAt ℝ (Set.Ioi 0) u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact uniqueDiffWithinAt_Ioi 0
  · exact uniqueDiffOn_Ioi 0 u hpos

/-- Fractal derivative of dimension $\sigma$ of $f : \mathbb{R} \to E$ at $s \ge 0$, defined
via the reparametrization $u \mapsto f(u^{1/\sigma})$ on $(0, \infty)$ (yielding the right-hand
limit at $s = 0$ and the two-sided limit at $s > 0$; guarded to $0$ for $s < 0$). -/
@[expose] noncomputable def fractalDeriv (σ : ℝ) (f : ℝ → E) (s : ℝ) : E :=
  if 0 ≤ s then derivWithin (fun u : ℝ ↦ f (u ^ σ⁻¹)) (Set.Ioi 0) (s ^ σ) else 0

/-- Predicate asserting that $f : \mathbb{R} \to E$ has fractal derivative $d$ of order
$\sigma$ at $s \ge 0$, i.e., $(t^\sigma - s^\sigma)^{-1} \cdot (f(t) - f(s)) \to d$ as
$t \to s$ within $(0, \infty) \setminus \{s\}$. -/
@[expose] def HasFractalDerivAt (σ : ℝ) (f : ℝ → E) (d : E) (s : ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ (t ^ σ - s ^ σ)⁻¹ • (f t - f s))
    (𝓝[Set.Ioi 0 \ {s}] s) (𝓝 d)

/-- Definitional unfolding of `PollutedLake.fractalDeriv`. -/
lemma fractalDeriv_def (σ : ℝ) (f : ℝ → E) (s : ℝ) :
    fractalDeriv σ f s =
      if 0 ≤ s then derivWithin (fun u : ℝ ↦ f (u ^ σ⁻¹)) (Set.Ioi 0) (s ^ σ) else 0 := rfl

/-- Guarded vanishing of `PollutedLake.fractalDeriv` for $s < 0$. -/
theorem fractalDeriv_of_neg {s : ℝ} (hs : s < 0) (σ : ℝ) (f : ℝ → E) :
    fractalDeriv σ f s = 0 := by
  simp [fractalDeriv_def, hs.not_ge]

/-- For $s > 0$, `fractalDeriv σ f s` agrees with the ordinary derivative of
$u \mapsto f(u^{1/\sigma})$ at $s^\sigma$. -/
theorem fractalDeriv_of_pos {σ s : ℝ} (hs : 0 < s) (f : ℝ → E) :
    fractalDeriv σ f s = deriv (fun u : ℝ ↦ f (u ^ σ⁻¹)) (s ^ σ) := by
  simp only [fractalDeriv_def, hs.le, ↓reduceIte]
  exact derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (Real.rpow_pos_of_pos hs σ))

/-- At $\sigma = 1$ and $s > 0$, `fractalDeriv 1 f s = deriv f s`. -/
theorem fractalDeriv_one_of_pos {s : ℝ} (hs : 0 < s) (f : ℝ → E) :
    fractalDeriv 1 f s = deriv f s := by
  simp [fractalDeriv_of_pos hs]

/-- Equivalence between `HasFractalDerivAt` and `HasDerivWithinAt` of
$u \mapsto f(u^{1/\sigma})$ for $s \ge 0$, $\sigma > 0$. -/
theorem hasFractalDerivAt_iff_hasDerivWithinAt {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s)
    {f : ℝ → E} {d : E} :
    HasFractalDerivAt σ f d s ↔
      HasDerivWithinAt (fun u : ℝ ↦ f (u ^ σ⁻¹)) d (Set.Ioi 0) (s ^ σ) := by
  rw [HasFractalDerivAt, hasDerivWithinAt_iff_tendsto_slope]
  have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hpow_inv : ∀ {x : ℝ}, 0 ≤ x → (x ^ σ) ^ σ⁻¹ = x := fun hx ↦ by
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hσ.ne', Real.rpow_one]
  have hinv_pow : ∀ {u : ℝ}, 0 ≤ u → (u ^ σ⁻¹) ^ σ = u := fun hu ↦ by
    rw [← Real.rpow_mul hu, inv_mul_cancel₀ hσ.ne', Real.rpow_one]
  have hf_eq : (fun u ↦ f (u ^ σ⁻¹)) (s ^ σ) = f s := by dsimp only; rw [hpow_inv hs]
  constructor
  · intro ht
    have hmap : Filter.Tendsto (fun u : ℝ ↦ u ^ σ⁻¹)
        (𝓝[Set.Ioi 0 \ {s ^ σ}] (s ^ σ)) (𝓝[Set.Ioi 0 \ {s}] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousWithinAt (fun u : ℝ ↦ u ^ σ⁻¹) (Set.Ici 0) (s ^ σ) :=
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ_inv.le).continuousWithinAt
            (Real.rpow_nonneg hs σ)
        have hsub : Set.Ioi (0 : ℝ) \ {s ^ σ} ⊆ Set.Ici 0 :=
          Set.sdiff_subset.trans Set.Ioi_subset_Ici_self
        simpa [hpow_inv hs] using (hcont.mono hsub).tendsto
      · filter_upwards [self_mem_nhdsWithin] with u hu
        refine ⟨Real.rpow_pos_of_pos hu.1 σ⁻¹, fun heq ↦ hu.2 ?_⟩
        calc u = (u ^ σ⁻¹) ^ σ := (hinv_pow hu.1.le).symm
          _ = s ^ σ := by rw [heq]
    refine (ht.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_apply, slope_def_module, hf_eq, hinv_pow hu.1.le]
  · intro ht
    have hmap : Filter.Tendsto (fun t : ℝ ↦ t ^ σ)
        (𝓝[Set.Ioi 0 \ {s}] s) (𝓝[Set.Ioi 0 \ {s ^ σ}] (s ^ σ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ σ) (Set.Ici 0) s :=
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ.le).continuousWithinAt hs
        have hsub : Set.Ioi (0 : ℝ) \ {s} ⊆ Set.Ici 0 :=
          Set.sdiff_subset.trans Set.Ioi_subset_Ici_self
        exact (hcont.mono hsub).tendsto
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine ⟨Real.rpow_pos_of_pos ht.1 σ, fun heq ↦ ht.2 ?_⟩
        calc t = (t ^ σ) ^ σ⁻¹ := (hpow_inv ht.1.le).symm
          _ = (s ^ σ) ^ σ⁻¹ := by rw [heq]
          _ = s := hpow_inv hs
    refine (ht.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, slope_def_module, hf_eq, hpow_inv ht.1.le]

/-- If `HasFractalDerivAt σ f d s` holds at $s \ge 0$ with $\sigma > 0$, then
`fractalDeriv σ f s = d`. -/
theorem HasFractalDerivAt.fractalDeriv {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s)
    {f : ℝ → E} {d : E} (hf : HasFractalDerivAt σ f d s) :
    fractalDeriv σ f s = d := by
  simp only [fractalDeriv_def, hs, ↓reduceIte]
  exact ((hasFractalDerivAt_iff_hasDerivWithinAt hσ hs).mp hf).derivWithin
    (uniqueDiffWithinAt_Ioi_of_nonneg (Real.rpow_nonneg hs σ))

/-- Chain rule for classical derivatives: if $f$ has derivative $f'$ at $s > 0$ and $\sigma > 0$,
then `HasFractalDerivAt σ f ((σ * s ^ (σ - 1))⁻¹ • f') s`. -/
theorem HasDerivAt.hasFractalDerivAt {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {f : ℝ → E} {f' : E} (hf : HasDerivAt f f' s) :
    HasFractalDerivAt σ f ((σ * s ^ (σ - 1))⁻¹ • f') s := by
  rw [hasFractalDerivAt_iff_hasDerivWithinAt hσ hs.le]
  have hsσ : 0 < s ^ σ := Real.rpow_pos_of_pos hs σ
  have hpow_inv : (s ^ σ) ^ σ⁻¹ = s := by
    rw [← Real.rpow_mul hs.le, mul_inv_cancel₀ hσ.ne', Real.rpow_one]
  have h_in : HasDerivAt (fun u : ℝ ↦ u ^ σ⁻¹) (σ⁻¹ * (s ^ σ) ^ (σ⁻¹ - 1)) (s ^ σ) :=
    Real.hasDerivAt_rpow_const (Or.inl hsσ.ne')
  have hf' : HasDerivAt f f' ((s ^ σ) ^ σ⁻¹) := hpow_inv.symm ▸ hf
  have h_comp := (hf'.scomp (s ^ σ) h_in).hasDerivWithinAt (s := Set.Ioi 0)
  rw [Function.comp_def] at h_comp
  refine h_comp.congr_deriv ?_
  have hexp : (s ^ σ) ^ (σ⁻¹ - 1) = (s ^ (σ - 1))⁻¹ := by
    rw [← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
    congr 1; field_simp [hσ.ne']; ring
  rw [hexp, mul_inv, mul_comm (σ⁻¹) ((s ^ (σ - 1))⁻¹)]

/-- Chain rule relating `fractalDeriv` and `deriv` at $s > 0$:
$\frac{\mathrm{d}f}{\mathrm{d}s^\sigma}(s) = (\sigma s^{\sigma - 1})^{-1} f'(s)$. -/
theorem fractalDeriv_eq_smul_deriv {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {f : ℝ → E} (hf : DifferentiableAt ℝ f s) :
    fractalDeriv σ f s = (σ * s ^ (σ - 1))⁻¹ • deriv f s :=
  (HasDerivAt.hasFractalDerivAt hσ hs hf.hasDerivAt).fractalDeriv hσ hs.le

/-- Chain rule identity relating the scaled fractal derivative and classical derivative at $s > 0$:
$\sigma s^{\sigma - 1} \frac{\mathrm{d}f}{\mathrm{d}s^\sigma}(s) = f'(s)$. -/
theorem smul_fractalDeriv_eq_deriv {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {f : ℝ → E} (hf : DifferentiableAt ℝ f s) :
    (σ * s ^ (σ - 1)) • fractalDeriv σ f s = deriv f s := by
  rw [fractalDeriv_eq_smul_deriv hσ hs hf,
    smul_inv_smul₀ (mul_ne_zero hσ.ne' (Real.rpow_pos_of_pos hs (σ - 1)).ne')]

/-- Constant functions have vanishing fractal derivative. -/
@[simp] theorem fractalDeriv_const (σ : ℝ) (c : E) (s : ℝ) :
    fractalDeriv σ (fun _ ↦ c) s = 0 := by
  rw [fractalDeriv_def]
  split_ifs
  · exact congrFun (derivWithin_const (𝕜 := ℝ) (s := Set.Ioi 0) c) (s ^ σ)
  · rfl

/-- The fractal derivative of $t \mapsto t^\sigma$ equals $1$ for $s \ge 0$ and $\sigma > 0$. -/
theorem fractalDeriv_rpow_self {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) :
    fractalDeriv σ (fun t : ℝ ↦ t ^ σ) s = 1 := by
  have hinv_pow : ∀ u ∈ Set.Ioi (0 : ℝ), (u ^ σ⁻¹) ^ σ = u := fun u hu ↦ by
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hσ.ne', Real.rpow_one]
  have h0 : ((s ^ σ) ^ σ⁻¹) ^ σ = s ^ σ := by
    rw [← Real.rpow_mul (Real.rpow_nonneg hs σ), inv_mul_cancel₀ hσ.ne', Real.rpow_one]
  have hd : HasDerivWithinAt (fun u : ℝ ↦ (u ^ σ⁻¹) ^ σ) 1 (Set.Ioi 0) (s ^ σ) :=
    (hasDerivWithinAt_id (s ^ σ) (Set.Ioi 0)).congr hinv_pow h0
  simp only [fractalDeriv_def, hs, ↓reduceIte]
  exact hd.derivWithin (uniqueDiffWithinAt_Ioi_of_nonneg (Real.rpow_nonneg hs σ))

/-- Generalized Mittag-Leffler kernel
$\mathbb{E}_\theta\!\left[-\frac{\theta}{1 - \theta} u^\theta\right]$. -/
@[expose]
noncomputable def ffmlKernel (θ u : ℝ) : ℝ :=
  Real.mittagLefflerOne θ (-(θ / (1 - θ)) * u ^ θ)

/-- Definitional unfolding of `PollutedLake.ffmlKernel`. -/
lemma ffmlKernel_def (θ u : ℝ) :
    ffmlKernel θ u = Real.mittagLefflerOne θ (-(θ / (1 - θ)) * u ^ θ) := rfl

/-- Evaluation of `ffmlKernel` at $u = 0$ for $\theta > 0$ and $\theta \neq 1$. -/
@[simp, grind =] theorem ffmlKernel_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    ffmlKernel θ 0 = 1 := by
  have _ := hθ1
  rw [ffmlKernel_def]
  simp [Real.zero_rpow hθ0.ne', Real.mittagLefflerOne_def, Real.mittagLeffler_def]

/-- Continuity of `ffmlKernel θ` on $[0, \infty)$ for $\theta > 0$ and $\theta \neq 1$. -/
theorem continuousOn_ffmlKernel {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≠ 1) :
    ContinuousOn (ffmlKernel θ) (Set.Ici 0) := by
  have _ := hθ1
  have hml : Continuous (Real.mittagLefflerOne θ) := (Real.contDiff_mittagLefflerOne hθ0).continuous
  exact hml.comp_continuousOn (continuousOn_const.mul (continuousOn_id.rpow_const
    fun _ _ ↦ Or.inr hθ0.le))

/-- Atangana–Baleanu–Riemann–Liouville derivative ${}^{\mathbf{ABR}}\mathcal{D}_{a,s}^\theta f(s)$,
extended at $\theta = 1$ by $f'(s)$. -/
@[expose]
noncomputable def abrDeriv (θ a : ℝ) (f : ℝ → E) (s : ℝ) : E :=
  if θ = 1 then deriv f s
  else (abConst θ / (1 - θ)) • deriv (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s

/-- Fractal-fractional Atangana–Baleanu–Mittag-Leffler derivative
${}^{\mathbf{FFML}}\mathcal{D}_{a,s}^{(\theta,\sigma)} f(s)$, extended at $\theta = 1$ by the
fractal derivative $\mathrm{d}f/\mathrm{d}s^\sigma$. -/
@[expose]
noncomputable def ffmlDeriv (θ σ a : ℝ) (f : ℝ → E) (s : ℝ) : E :=
  if θ = 1 then fractalDeriv σ f s
  else (abConst θ / (1 - θ)) • fractalDeriv σ (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s

/-- Definitional unfolding of `PollutedLake.abrDeriv`. -/
lemma abrDeriv_def (θ a : ℝ) (f : ℝ → E) (s : ℝ) :
    abrDeriv θ a f s =
      if θ = 1 then deriv f s
      else (abConst θ / (1 - θ)) • deriv (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s :=
  rfl

/-- Definitional unfolding of `PollutedLake.ffmlDeriv`. -/
lemma ffmlDeriv_def (θ σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlDeriv θ σ a f s =
      if θ = 1 then fractalDeriv σ f s
      else (abConst θ / (1 - θ)) •
        fractalDeriv σ (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s := rfl

@[simp, grind =] theorem abrDeriv_one (a : ℝ) (f : ℝ → E) (s : ℝ) :
    abrDeriv 1 a f s = deriv f s := by simp [abrDeriv_def]

@[simp, grind =] theorem ffmlDeriv_one (σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlDeriv 1 σ a f s = fractalDeriv σ f s := by simp [ffmlDeriv_def]

/-- Explicit Mittag-Leffler integral formula for `abrDeriv` when $\theta \neq 1$. -/
theorem abrDeriv_of_ne_one {θ : ℝ} (hθ : θ ≠ 1) (a : ℝ) (f : ℝ → E) (s : ℝ) :
    abrDeriv θ a f s =
      (abConst θ / (1 - θ)) • deriv (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s := by
  simp [abrDeriv_def, hθ]

/-- Explicit Mittag-Leffler fractal-integral formula for `ffmlDeriv` when $\theta \neq 1$. -/
theorem ffmlDeriv_of_ne_one {θ : ℝ} (hθ : θ ≠ 1) (σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlDeriv θ σ a f s =
      (abConst θ / (1 - θ)) •
        fractalDeriv σ (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s := by
  simp [ffmlDeriv_def, hθ]

/-- Chain-rule identity relating `abrDeriv` and `ffmlDeriv`:
${}^{\mathbf{ABR}}\mathcal{D}_{a,s}^\theta f(s) = \sigma s^{\sigma - 1} \cdot
{}^{\mathbf{FFML}}\mathcal{D}_{a,s}^{(\theta,\sigma)} f(s)$ for $\sigma > 0$ and $s > 0$. -/
theorem abrDeriv_eq_smul_ffmlDeriv {θ σ a s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (f : ℝ → E)
    (hf : if θ = 1 then DifferentiableAt ℝ f s
      else DifferentiableAt ℝ (fun t ↦ ∫ w in a..t, ffmlKernel θ (t - w) • f w) s) :
    abrDeriv θ a f s = (σ * s ^ (σ - 1)) • ffmlDeriv θ σ a f s := by
  by_cases hθ : θ = 1
  · subst hθ
    simp only [↓reduceIte] at hf
    rw [abrDeriv_one, ffmlDeriv_one, smul_fractalDeriv_eq_deriv hσ hs hf]
  · simp only [hθ, ↓reduceIte] at hf
    rw [abrDeriv_of_ne_one hθ, ffmlDeriv_of_ne_one hθ, smul_comm,
      smul_fractalDeriv_eq_deriv hσ hs hf]

/-- Fractal-fractional Atangana–Baleanu–Mittag-Leffler integral operator:
$${}^{\mathbf{FFML}}\mathcal{I}_{a,s}^{(\theta,\sigma)} f(s) =
\frac{\theta\sigma}{\mathcal{AB}(\theta)\Gamma(\theta)}
\int_a^s \mathfrak{w}^{\sigma - 1} (s - \mathfrak{w})^{\theta - 1} f(\mathfrak{w})\,
\mathrm{d}\mathfrak{w} + \frac{(1 - \theta)\sigma s^{\sigma - 1}}{\mathcal{AB}(\theta)} f(s).$$ -/
@[expose] noncomputable def ffmlIntegral (θ σ a : ℝ) (f : ℝ → E) (s : ℝ) : E :=
  (θ * σ / (abConst θ * Real.Gamma θ)) •
    (∫ w in a..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) +
    ((1 - θ) * σ * s ^ (σ - 1) / abConst θ) • f s

/-- Definitional unfolding of `PollutedLake.ffmlIntegral`. -/
lemma ffmlIntegral_def (θ σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlIntegral θ σ a f s =
      (θ * σ / (abConst θ * Real.Gamma θ)) •
        (∫ w in a..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) +
        ((1 - θ) * σ * s ^ (σ - 1) / abConst θ) • f s := rfl

@[simp, grind =] theorem ffmlIntegral_same (θ σ a : ℝ) (f : ℝ → E) :
    ffmlIntegral θ σ a f a = ((1 - θ) * σ * a ^ (σ - 1) / abConst θ) • f a := by
  simp [ffmlIntegral_def]

@[simp, grind =] theorem ffmlIntegral_one_left (σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlIntegral 1 σ a f s = σ • ∫ w in a..s, (w ^ (σ - 1)) • f w := by
  simp [ffmlIntegral_def]

/-- Classical integral reduction at $\theta = \sigma = 1$:
`${}^{\mathbf{FFML}}\mathcal{I}_{a,s}^{(1,1)} f(s)` equals $\int_a^s f(\mathfrak{w})\,
\mathrm{d}\mathfrak{w}$. -/
theorem ffmlIntegral_one_one (a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlIntegral 1 1 a f s = ∫ w in a..s, f w := by simp [ffmlIntegral_one_left]

@[simp] theorem ffmlIntegral_zero (θ σ a s : ℝ) :
    ffmlIntegral θ σ a (0 : ℝ → E) s = 0 := by simp [ffmlIntegral_def]

@[simp] theorem ffmlIntegral_neg (θ σ a : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlIntegral θ σ a (-f) s = -ffmlIntegral θ σ a f s := by
  simp only [ffmlIntegral_def, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg]
  abel

@[simp] theorem ffmlIntegral_const_smul (θ σ a r : ℝ) (f : ℝ → E) (s : ℝ) :
    ffmlIntegral θ σ a (r • f) s = r • ffmlIntegral θ σ a f s := by
  simp only [ffmlIntegral_def, Pi.smul_apply, smul_comm _ r, intervalIntegral.integral_smul,
    smul_add]

/-- Additivity of `ffmlIntegral` on integrable functions. -/
theorem ffmlIntegral_add {θ σ a s : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) volume a s)
    (hg : IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • g w) volume a s) :
    ffmlIntegral θ σ a (f + g) s = ffmlIntegral θ σ a f s + ffmlIntegral θ σ a g s := by
  simp only [ffmlIntegral_def, Pi.add_apply, smul_add, intervalIntegral.integral_add hf hg]
  abel

/-- Subtractivity of `ffmlIntegral` on integrable functions. -/
theorem ffmlIntegral_sub {θ σ a s : ℝ} {f g : ℝ → E}
    (hf : IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) volume a s)
    (hg : IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • g w) volume a s) :
    ffmlIntegral θ σ a (f - g) s = ffmlIntegral θ σ a f s - ffmlIntegral θ σ a g s := by
  simp only [ffmlIntegral_def, Pi.sub_apply, smul_sub, intervalIntegral.integral_sub hf hg]
  abel

/-! ### Beta–Gamma Kernel Integrability, Exact Evaluation, and Continuity -/

/-- Interval integrability of the Euler Beta kernel $w^{\sigma - 1}(s - w)^{\theta - 1}$ on
$[0, s]$ for $\theta, \sigma > 0$ and $s \ge 0$. -/
theorem intervalIntegrable_rpow_mul_sub_rpow {θ σ s : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hs : 0 ≤ s) :
    IntervalIntegrable (fun w : ℝ ↦ w ^ (σ - 1) * (s - w) ^ (θ - 1)) volume 0 s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · exact IntervalIntegrable.refl
  · have hunit : IntervalIntegrable (fun t : ℝ ↦ t ^ (σ - 1) * (1 - t) ^ (θ - 1)) volume 0 1 :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hσ hθ ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩
    have hcomp : IntervalIntegrable
        (fun w : ℝ ↦ (w / s) ^ (σ - 1) * (1 - w / s) ^ (θ - 1)) volume 0 s := by
      have h := (hunit.comp_mul_left (c := s⁻¹)).const_mul (1 : ℝ)
      simpa [zero_div, div_one, inv_inv, div_eq_inv_mul] using h
    have hscale := hcomp.const_mul (s ^ (θ + σ - 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpos.le] at hscale ⊢
    refine hscale.congr_fun (fun w hw ↦ ?_) measurableSet_Ioc
    have hws : 0 ≤ s - w := sub_nonneg.mpr hw.2
    have hspow : s ^ (θ + σ - 2) / (s ^ (σ - 1) * s ^ (θ - 1)) = 1 := by
      rw [← Real.rpow_add hpos, show (σ - 1) + (θ - 1) = θ + σ - 2 by ring, div_self]
      exact (Real.rpow_pos_of_pos hpos _).ne'
    dsimp only
    rw [Real.div_rpow hw.1.le hpos.le,
      show 1 - w / s = (s - w) / s by field_simp [hpos.ne'], Real.div_rpow hws hpos.le]
    calc s ^ (θ + σ - 2) * (w ^ (σ - 1) / s ^ (σ - 1) * ((s - w) ^ (θ - 1) / s ^ (θ - 1)))
        = (s ^ (θ + σ - 2) / (s ^ (σ - 1) * s ^ (θ - 1))) *
            (w ^ (σ - 1) * (s - w) ^ (θ - 1)) := by ring
      _ = w ^ (σ - 1) * (s - w) ^ (θ - 1) := by rw [hspow, one_mul]

/-- Interval integrability of the weighted fractal-fractional integrand
$w \mapsto w^{\sigma - 1}(s - w)^{\theta - 1} f(w)$ on $[0, s]$ for any function continuous on
$[0, s]$. -/
theorem intervalIntegrable_ffml {θ σ s : ℝ} {f : ℝ → E} (hθ : 0 < θ) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hf : ContinuousOn f (Set.Icc 0 s)) :
    IntervalIntegrable (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) volume 0 s :=
  (intervalIntegrable_rpow_mul_sub_rpow hθ hσ hs).smul_continuousOn
    (by simpa [Set.uIcc_of_le hs] using hf)

/-- Exact Euler Beta/Gamma evaluation of the fractal-fractional kernel integral on $[0, s]$ for
$\theta, \sigma > 0$ and $s > 0$:
$$\int_0^s w^{\sigma - 1} (s - w)^{\theta - 1}\,\mathrm{d}w =
s^{\theta + \sigma - 1} \frac{\Gamma(\theta)\Gamma(\sigma)}{\Gamma(\theta + \sigma)}.$$ -/
theorem integral_rpow_mul_sub_rpow_eq_gamma {θ σ s : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hs : 0 < s) :
    ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * (s - w) ^ (θ - 1) =
      s ^ (θ + σ - 1) * (Real.Gamma θ * Real.Gamma σ / Real.Gamma (θ + σ)) := by
  have hunit : ∫ t in (0 : ℝ)..1, t ^ (σ - 1) * (1 - t) ^ (θ - 1) =
      Real.Gamma θ * Real.Gamma σ / Real.Gamma (θ + σ) := by
    rw [TauCeti.integral_rpow_mul_one_sub_rpow hσ hθ, ProbabilityTheory.beta,
      mul_comm (Real.Gamma σ), add_comm σ θ]
  have hcomp := intervalIntegral.smul_integral_comp_mul_left
    (fun w ↦ w ^ (σ - 1) * (s - w) ^ (θ - 1)) s (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have heq : ∫ t in (0 : ℝ)..1, (s * t) ^ (σ - 1) * (s - s * t) ^ (θ - 1) =
      s ^ (θ + σ - 2) * ∫ t in (0 : ℝ)..1, t ^ (σ - 1) * (1 - t) ^ (θ - 1) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [show s - s * t = s * (1 - t) by ring, Real.mul_rpow hs.le ht.1.le,
      Real.mul_rpow hs.le (sub_nonneg.mpr ht.2.le), mul_mul_mul_comm, ← Real.rpow_add hs,
      show (σ - 1) + (θ - 1) = θ + σ - 2 by ring]
  rw [← hcomp, heq, hunit, ← mul_assoc]
  congr 1
  calc s * s ^ (θ + σ - 2) = s ^ (1 : ℝ) * s ^ (θ + σ - 2) := by rw [Real.rpow_one]
    _ = s ^ (θ + σ - 1) := by rw [← Real.rpow_add hs]; congr 1; ring

/-- Extension of `integral_rpow_mul_sub_rpow_eq_gamma` to $s \ge 0$ when $\theta + \sigma > 1$
(in particular whenever $\theta = 1$ or $\sigma = 1$). -/
theorem integral_rpow_mul_sub_rpow_eq_gamma_of_nonneg {θ σ s : ℝ} (hθ : 0 < θ) (hσ : 0 < σ)
    (hθσ : 1 < θ + σ) (hs : 0 ≤ s) :
    ∫ w in (0 : ℝ)..s, w ^ (σ - 1) * (s - w) ^ (θ - 1) =
      s ^ (θ + σ - 1) * (Real.Gamma θ * Real.Gamma σ / Real.Gamma (θ + σ)) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [Real.zero_rpow (by linarith : θ + σ - 1 ≠ 0)]
  · exact integral_rpow_mul_sub_rpow_eq_gamma hθ hσ hpos

private lemma integral_ffml_rescaled {θ σ S s : ℝ} {f : ℝ → E}
    (hθσ : 1 < θ + σ) (hS : 0 ≤ S) (hs : s ∈ Set.Icc 0 S) :
    (∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) =
      s ^ (θ + σ - 1) •
        ∫ t in (0 : ℝ)..1, (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) •
          f (Set.projIcc 0 S hS (s * t)) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simp [Real.zero_rpow (by linarith : θ + σ - 1 ≠ 0)]
  · have hcomp := intervalIntegral.smul_integral_comp_mul_left
      (fun w ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w) s (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hst : s * t ∈ Set.Icc 0 S :=
      ⟨mul_nonneg hpos.le ht.1.le, (mul_le_of_le_one_right hpos.le ht.2.le).trans hs.2⟩
    rw [Set.projIcc_of_mem hS hst, show s - s * t = s * (1 - t) by ring,
      Real.mul_rpow hpos.le ht.1.le, Real.mul_rpow hpos.le (sub_nonneg.mpr ht.2.le),
      smul_smul, smul_smul]
    congr 1
    calc s * ((s ^ (σ - 1) * t ^ (σ - 1)) * (s ^ (θ - 1) * (1 - t) ^ (θ - 1)))
        = (s ^ (1 : ℝ) * (s ^ (σ - 1) * s ^ (θ - 1))) *
            (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) := by rw [Real.rpow_one]; ring
      _ = s ^ (θ + σ - 1) * (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 2; ring

/-- Continuity on $[0, S]$ of $s \mapsto {}^{\mathbf{FFML}}\mathcal{I}_{0,s}^{(\theta,\sigma)} f(s)$
whenever $\theta > 0$, $\sigma > 0$, $\theta = 1 \lor \sigma = 1$, and $f$ is continuous on
$[0, S]$. -/
theorem continuousOn_ffmlIntegral {θ σ S : ℝ} {f : ℝ → E}
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1) (hS : 0 ≤ S)
    (hf : ContinuousOn f (Set.Icc 0 S)) :
    ContinuousOn (ffmlIntegral θ σ 0 f) (Set.Icc 0 S) := by
  have hθσ : 1 < θ + σ := by rcases hreg with rfl | rfl <;> linarith
  let fext : ℝ → E := fun u ↦ f (Set.projIcc 0 S hS u)
  have hfext_cont : Continuous fext :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hint_cont : Continuous fun s : ℝ ↦
      ∫ t in (0 : ℝ)..1, (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) • fext (s * t) := by
    let F : ℝ → ℝ → E := fun s t ↦ (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) • fext (s * t)
    let bound : ℝ → ℝ := fun t ↦ (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) * M
    have hunit : IntervalIntegrable (fun t : ℝ ↦ t ^ (σ - 1) * (1 - t) ^ (θ - 1)) volume 0 1 :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hσ0 hθ0 ⟨le_rfl, zero_le_one⟩
        ⟨zero_le_one, le_rfl⟩
    refine intervalIntegral.continuous_of_dominated_interval (bound := bound) ?_ ?_
      (hunit.mul_const M) ?_
    · intro s
      have hcont_st : Continuous fun t : ℝ ↦ fext (s * t) :=
        hfext_cont.comp (continuous_const.mul continuous_id)
      rw [Set.uIoc_of_le zero_le_one]
      exact (hunit.smul_continuousOn hcont_st.continuousOn).1.aestronglyMeasurable
    · intro s
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hpos : 0 ≤ t ^ (σ - 1) * (1 - t) ^ (θ - 1) :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
      dsimp only [F, bound]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact mul_le_mul_of_nonneg_left (hM _ (Subtype.coe_prop _)) hpos
    · exact ae_of_all _ fun _ _ ↦
        continuous_const.smul (hfext_cont.comp (continuous_id.mul continuous_const))
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ (θ + σ - 1)) (Set.Icc 0 S) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hmain_cont : ContinuousOn
      (fun s : ℝ ↦ (θ * σ / (abConst θ * Real.Gamma θ)) • (s ^ (θ + σ - 1) •
        ∫ t in (0 : ℝ)..1, (t ^ (σ - 1) * (1 - t) ^ (θ - 1)) • fext (s * t))) (Set.Icc 0 S) :=
    continuousOn_const.smul (hrpow_cont.smul hint_cont.continuousOn)
  have hbd_cont : ContinuousOn
      (fun s : ℝ ↦ ((1 - θ) * σ * s ^ (σ - 1) / abConst θ) • f s) (Set.Icc 0 S) := by
    rcases hreg with rfl | rfl
    · simp only [sub_self, zero_mul, zero_div, zero_smul]; exact continuousOn_const
    · simp only [sub_self, Real.rpow_zero, mul_one]; exact continuousOn_const.smul hf
  refine (hmain_cont.add hbd_cont).congr fun s hs ↦ ?_
  rw [ffmlIntegral_def, integral_ffml_rescaled hθσ hS hs]
  rfl

/-! ### Contraction/Growth Coefficient and Integral Bounds -/

/-- Scalar operator bound coefficient
$\Lambda(\theta, \sigma, S) = \frac{(1 - \theta)\sigma S^{\sigma - 1}}{\mathcal{AB}(\theta)} +
\frac{\theta\sigma S^{\theta + \sigma - 1} \Gamma(\sigma)}
{\mathcal{AB}(\theta)\Gamma(\theta + \sigma)}$. -/
@[expose] noncomputable def ffmlCoeff (θ σ S : ℝ) : ℝ :=
  (1 - θ) * σ * S ^ (σ - 1) / abConst θ +
    θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ))

/-- Definitional unfolding of `PollutedLake.ffmlCoeff`. -/
lemma ffmlCoeff_def (θ σ S : ℝ) :
    ffmlCoeff θ σ S =
      (1 - θ) * σ * S ^ (σ - 1) / abConst θ +
        θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ)) := rfl

/-- Nonnegativity of `PollutedLake.ffmlCoeff` for $\theta \in [0, 1]$, $\sigma \ge 0$, $S \ge 0$. -/
theorem ffmlCoeff_nonneg {θ σ S : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hσ0 : 0 ≤ σ) (hS : 0 ≤ S) :
    0 ≤ ffmlCoeff θ σ S := by
  have hab : 0 < abConst θ := abConst_pos hθ0 hθ1
  have h1 : 0 ≤ (1 - θ) * σ * S ^ (σ - 1) / abConst θ :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hσ0) (Real.rpow_nonneg hS _)) hab.le
  have h2 : 0 ≤ θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ)) := by
    rcases eq_or_lt_of_le hθ0 with rfl | hθp
    · simp
    rcases eq_or_lt_of_le hσ0 with rfl | hσp
    · simp
    have hG1 : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσp
    have hG2 : 0 < Real.Gamma (θ + σ) := Real.Gamma_pos_of_pos (by positivity)
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθp.le hσp.le)
      (Real.rpow_nonneg hS _)) hG1.le) (mul_pos hab hG2).le
  rw [ffmlCoeff_def]; exact add_nonneg h1 h2

/-- Strict positivity of `PollutedLake.ffmlCoeff` for $\theta \in (0, 1]$, $\sigma > 0$, $S > 0$. -/
theorem ffmlCoeff_pos {θ σ S : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hS : 0 < S) :
    0 < ffmlCoeff θ σ S := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have h1 : 0 ≤ (1 - θ) * σ * S ^ (σ - 1) / abConst θ :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) hσ0.le) (Real.rpow_nonneg hS.le _))
      hab.le
  have h2 : 0 < θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ)) :=
    div_pos (mul_pos (mul_pos (mul_pos hθ0 hσ0) (Real.rpow_pos_of_pos hS _))
      (Real.Gamma_pos_of_pos hσ0)) (mul_pos hab (Real.Gamma_pos_of_pos (by positivity)))
  rw [ffmlCoeff_def]; linarith

/-- Specialization of `ffmlCoeff` at $\theta = 1$: $\Lambda(1, \sigma, S) = S^\sigma$. -/
theorem ffmlCoeff_one_left {σ S : ℝ} (hσ : 0 < σ) : ffmlCoeff 1 σ S = S ^ σ := by
  have hG : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ).ne'
  rw [ffmlCoeff_def, sub_self, zero_mul, zero_mul, zero_div, zero_add, abConst_one, one_mul,
    one_mul, add_sub_cancel_left, add_comm 1 σ, Real.Gamma_add_one hσ.ne']
  field_simp [hσ.ne', hG]

/-- Specialization of `ffmlCoeff` at $\sigma = 1$:
$\Lambda(\theta, 1, S) = \frac{1 - \theta}{\mathcal{AB}(\theta)} +
\frac{S^\theta}{\mathcal{AB}(\theta)\Gamma(\theta)}$. -/
theorem ffmlCoeff_one_right {θ : ℝ} (hθ : 0 < θ) (S : ℝ) :
    ffmlCoeff θ 1 S = (1 - θ) / abConst θ + S ^ θ / (abConst θ * Real.Gamma θ) := by
  have hG : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  rw [ffmlCoeff_def, sub_self, Real.rpow_zero, mul_one, mul_one, mul_one, add_sub_cancel_right,
    Real.Gamma_one, mul_one, Real.Gamma_add_one hθ.ne']
  field_simp [hθ.ne', hG]

/-- Specialization of `ffmlCoeff` at $\theta = \sigma = 1$: $\Lambda(1, 1, S) = S$. -/
@[simp] theorem ffmlCoeff_one_one (S : ℝ) : ffmlCoeff 1 1 S = S := by
  rw [ffmlCoeff_one_left zero_lt_one, Real.rpow_one]

/-- Sharp norm bound for `ffmlIntegral` on $[0, S]$ whenever $\theta = 1 \lor \sigma = 1$:
$\|{}^{\mathbf{FFML}}\mathcal{I}_{0,s}^{(\theta,\sigma)} f(s)\| \le \Lambda(\theta, \sigma, S) M$
for $0 \le s \le S$ and $\|f\| \le M$ on $[0, s]$. -/
theorem norm_ffmlIntegral_le_ffmlCoeff {θ σ S s M : ℝ} {f : ℝ → E}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hs0 : 0 ≤ s) (hsS : s ≤ S) (hM0 : 0 ≤ M) (hf : ∀ w ∈ Set.Icc 0 s, ‖f w‖ ≤ M) :
    ‖ffmlIntegral θ σ 0 f s‖ ≤ ffmlCoeff θ σ S * M := by
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  have hGθσ : 0 < Real.Gamma (θ + σ) := Real.Gamma_pos_of_pos (by positivity)
  have hθσ : 1 < θ + σ := by rcases hreg with rfl | rfl <;> linarith
  have hdom : IntervalIntegrable (fun w : ℝ ↦ (w ^ (σ - 1) * (s - w) ^ (θ - 1)) * M) volume 0 s :=
    (intervalIntegrable_rpow_mul_sub_rpow hθ0 hσ0 hs0).mul_const M
  have hint_norm : ‖∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w‖ ≤
      ∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) * M := by
    refine intervalIntegral.norm_integral_le_of_norm_le hs0 ?_ hdom
    filter_upwards with w hw
    have hw_ker : 0 ≤ w ^ (σ - 1) * (s - w) ^ (θ - 1) :=
      mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_ker]
    exact mul_le_mul_of_nonneg_left (hf w ⟨hw.1.le, hw.2⟩) hw_ker
  have hint_eval : (∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) * M) =
      s ^ (θ + σ - 1) * (Real.Gamma θ * Real.Gamma σ / Real.Gamma (θ + σ)) * M := by
    rw [intervalIntegral.integral_mul_const,
      integral_rpow_mul_sub_rpow_eq_gamma_of_nonneg hθ0 hσ0 hθσ hs0]
  have hc1_nn : 0 ≤ θ * σ / (abConst θ * Real.Gamma θ) :=
    div_nonneg (mul_nonneg hθ0.le hσ0.le) (mul_pos hab hGθ).le
  have hpow_le : s ^ (θ + σ - 1) ≤ S ^ (θ + σ - 1) :=
    Real.rpow_le_rpow hs0 hsS (by linarith)
  have hterm1 : ‖(θ * σ / (abConst θ * Real.Gamma θ)) •
      ∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w‖ ≤
      (θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ))) * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1_nn]
    calc (θ * σ / (abConst θ * Real.Gamma θ)) *
          ‖∫ w in (0 : ℝ)..s, (w ^ (σ - 1) * (s - w) ^ (θ - 1)) • f w‖
        ≤ (θ * σ / (abConst θ * Real.Gamma θ)) *
            (s ^ (θ + σ - 1) * (Real.Gamma θ * Real.Gamma σ / Real.Gamma (θ + σ)) * M) := by
          gcongr; exact hint_norm.trans_eq hint_eval
      _ = (θ * σ * s ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ))) * M := by
          field_simp [hGθ.ne', hab.ne', hGθσ.ne']
      _ ≤ (θ * σ * S ^ (θ + σ - 1) * Real.Gamma σ / (abConst θ * Real.Gamma (θ + σ))) * M := by
          gcongr
  have hterm2 : ‖((1 - θ) * σ * s ^ (σ - 1) / abConst θ) • f s‖ ≤
      ((1 - θ) * σ * S ^ (σ - 1) / abConst θ) * M := by
    rcases hreg with rfl | rfl
    · simp
    · have hc2_nn : 0 ≤ (1 - θ) * 1 / abConst θ :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) zero_le_one) hab.le
      simp only [sub_self, Real.rpow_zero, mul_one, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hθ1) hab.le)]
      exact mul_le_mul_of_nonneg_left (hf s ⟨hs0, le_rfl⟩) (by simpa using hc2_nn)
  rw [ffmlIntegral_def, ffmlCoeff_def, add_comm ((1 - θ) * σ * S ^ (σ - 1) / abConst θ), add_mul]
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-! ### Fixed-Point Integral Operator on Path Space -/

/-- Unbundled pointwise formula for the fractal-fractional Picard fixed-point operator evaluated at
$s \in \mathbb{R}$, extending `K : LakePath S` outside $[0, S]$ via `Set.projIcc`. -/
@[expose]
noncomputable def ffmlRaw (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) : LakeState :=
  K₀ + ffmlIntegral θ σ 0 (fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS w))) s

/-- Definitional unfolding of `PollutedLake.ffmlRaw`. -/
lemma ffmlRaw_def (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (K₀ : LakeState) (K : LakePath S) (s : ℝ) :
    ffmlRaw N c θ σ S hS K₀ K s =
      K₀ + ffmlIntegral θ σ 0 (fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS w))) s := rfl

/-- Continuity on $[0, S]$ of `ffmlRaw` whenever $\theta > 0$, $\sigma > 0$,
$\theta = 1 \lor \sigma = 1$, and $c$ is continuous on $[0, S]$. -/
theorem continuousOn_ffmlRaw (N : LakeNetwork) {c : ℝ → ℝ} {θ σ S : ℝ} (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K : LakePath S) :
    ContinuousOn (ffmlRaw N c θ σ S hS K₀ K) (Set.Icc 0 S) :=
  continuousOn_const.add
    (continuousOn_ffmlIntegral hθ0 hσ0 hreg hS (N.continuousOn_rhs_comp hS hc K))

/-- Bundled fixed-point operator $F : \mathrm{LakePath}\ S \to \mathrm{LakePath}\ S$ under the
non-singular boundary condition $\theta = 1 \lor \sigma = 1$. -/
@[expose]
noncomputable def ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K : LakePath S) : LakePath S :=
  ⟨fun s ↦ ffmlRaw N c θ σ S hS K₀ K s.1,
    (continuousOn_ffmlRaw N hS hθ0 hσ0 hreg hc K₀ K).domRestrict⟩

@[simp, grind =] theorem ffmlMap_apply (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K : LakePath S)
    (s : Set.Icc (0 : ℝ) S) :
    ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K s = ffmlRaw N c θ σ S hS K₀ K s.1 := rfl

/-- At $\theta = 1$, the fixed-point operator satisfies $F(K)(0) = K_0$. -/
theorem ffmlMap_zero_of_one_left (N : LakeNetwork) (c : ℝ → ℝ) (σ S : ℝ) (hS : 0 ≤ S)
    (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K : LakePath S) :
    ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K
      ⟨0, Set.left_mem_Icc.mpr hS⟩ = K₀ := by
  simp [ffmlMap_apply, ffmlRaw_def]

/-- At $\sigma = 1$, the fixed-point operator evaluates at $s = 0$ to
$F(K)(0) = K_0 + \frac{1 - \theta}{\mathcal{AB}(\theta)} \mathbb{Q}(0, K(0))$. -/
theorem ffmlMap_zero_of_one_right (N : LakeNetwork) (c : ℝ → ℝ) (θ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hc : ContinuousOn c (Set.Icc 0 S))
    (K₀ : LakeState) (K : LakePath S) :
    ffmlMap N c θ 1 S hS hθ0 zero_lt_one (Or.inr rfl) hc K₀ K
      ⟨0, Set.left_mem_Icc.mpr hS⟩ =
      K₀ + ((1 - θ) / abConst θ) • N.rhs c 0 (K ⟨0, Set.left_mem_Icc.mpr hS⟩) := by
  simp [ffmlMap_apply, ffmlRaw_def, Set.projIcc_left]

/-- Quantitative growth bound for `ffmlMap`: if $\|\mathbb{Q}(s, K(s))\|_1 \le M$ on $[0, S]$, then
$\|F(K)\|_{\mathbb{X}} \le \|K_0\|_1 + \Lambda(\theta, \sigma, S) M$. -/
theorem norm_ffmlMap_le (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K : LakePath S) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ s : Set.Icc (0 : ℝ) S, ‖N.rhs c s.1 (K s)‖ ≤ M) :
    ‖ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K‖ ≤ ‖K₀‖ + ffmlCoeff θ σ S * M := by
  have hnn : 0 ≤ ‖K₀‖ + ffmlCoeff θ σ S * M :=
    add_nonneg (norm_nonneg K₀) (mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS) hM0)
  rw [ContinuousMap.norm_le _ hnn]
  intro s
  rw [ffmlMap_apply, ffmlRaw_def]
  refine (norm_add_le _ _).trans ?_
  gcongr
  refine norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2 hM0 fun w hw ↦ ?_
  have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
  simpa [Set.projIcc_of_mem hS hwS] using hM ⟨w, hwS⟩

/-- Global Lipschitz estimate on `LakePath S` for `ffmlMap`:
$\|F(K_1) - F(K_2)\|_{\mathbb{X}} \le
\Lambda(\theta, \sigma, S) \cdot 2 \max(\alpha_1, \alpha_2, \alpha_3)
\cdot \|K_1 - K_2\|_{\mathbb{X}}$. -/
theorem norm_ffmlMap_sub_le (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) (K₁ K₂ : LakePath S) :
    ‖ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₁ -
      ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₂‖ ≤
      ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) * ‖K₁ - K₂‖ := by
  let L : ℝ := 2 * max (max N.lip₁ N.lip₂) N.lip₃
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hM0 : 0 ≤ L * ‖K₁ - K₂‖ := mul_nonneg hL (norm_nonneg _)
  have hcoeff : 0 ≤ ffmlCoeff θ σ S := ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS
  rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hcoeff hL) (norm_nonneg _))]
  intro s
  have hf1 : ContinuousOn (fun w ↦ N.rhs c w (K₁ (Set.projIcc 0 S hS w))) (Set.Icc 0 s.1) :=
    (N.continuousOn_rhs_comp hS hc K₁).mono (Set.Icc_subset_Icc_right s.2.2)
  have hf2 : ContinuousOn (fun w ↦ N.rhs c w (K₂ (Set.projIcc 0 S hS w))) (Set.Icc 0 s.1) :=
    (N.continuousOn_rhs_comp hS hc K₂).mono (Set.Icc_subset_Icc_right s.2.2)
  rw [ContinuousMap.sub_apply, ffmlMap_apply, ffmlMap_apply, ffmlRaw_def, ffmlRaw_def,
    add_sub_add_left_eq_sub, ← ffmlIntegral_sub (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf1)
      (intervalIntegrable_ffml hθ0 hσ0 s.2.1 hf2)]
  have hbd : ∀ w ∈ Set.Icc 0 s.1,
      ‖N.rhs c w (K₁ (Set.projIcc 0 S hS w)) - N.rhs c w (K₂ (Set.projIcc 0 S hS w))‖ ≤
        L * ‖K₁ - K₂‖ := by
    intro w hw
    have hwS : w ∈ Set.Icc 0 S := ⟨hw.1, hw.2.trans s.2.2⟩
    rw [Set.projIcc_of_mem hS hwS]
    refine (N.norm_rhs_sub_le c w _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    simpa only [ContinuousMap.sub_apply] using norm_lakePath_apply_le (K₁ - K₂) ⟨w, hwS⟩
  calc ‖ffmlIntegral θ σ 0 (fun w ↦ N.rhs c w (K₁ (Set.projIcc 0 S hS w)) -
          N.rhs c w (K₂ (Set.projIcc 0 S hS w))) s.1‖
      ≤ ffmlCoeff θ σ S * (L * ‖K₁ - K₂‖) :=
        norm_ffmlIntegral_le_ffmlCoeff hθ0 hθ1 hσ0 hreg s.2.1 s.2.2 hM0 hbd
    _ = ffmlCoeff θ σ S * L * ‖K₁ - K₂‖ := by ring

/-- `PollutedLake.ffmlMap` is globally Lipschitz on `LakePath S`. -/
theorem lipschitzWith_ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    LipschitzWith
      ⟨ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃),
        mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS)
          (mul_nonneg (by norm_num)
            (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀) := by
  intro K₁ K₂
  let K : NNReal := ⟨ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃),
    mul_nonneg (ffmlCoeff_nonneg hθ0.le hθ1 hσ0.le hS) (mul_nonneg (by norm_num)
      (le_trans N.lip₁_nonneg (le_trans (le_max_left _ _) (le_max_left _ _))))⟩
  change edist (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₁)
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₂) ≤ K * edist K₁ K₂
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
  refine ENNReal.ofReal_le_ofReal ?_
  change dist (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₁)
      (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀ K₂) ≤
    ffmlCoeff θ σ S * (2 * max (max N.lip₁ N.lip₂) N.lip₃) * dist K₁ K₂
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_ffmlMap_sub_le N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀ K₁ K₂

/-- `PollutedLake.ffmlMap` is continuous on `LakePath S`. -/
theorem continuous_ffmlMap (N : LakeNetwork) (c : ℝ → ℝ) (θ σ S : ℝ) (hS : 0 ≤ S)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσ0 : 0 < σ) (hreg : θ = 1 ∨ σ = 1)
    (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) :
    Continuous (ffmlMap N c θ σ S hS hθ0 hσ0 hreg hc K₀) :=
  (lipschitzWith_ffmlMap N c θ σ S hS hθ0 hθ1 hσ0 hreg hc K₀).continuous

/-! ### Domain-Boundary Counterexamples for `0 < θ < 1` and `0 < σ < 1` -/

/-- Counterexample witnessing that `ffmlRaw` fails to map into continuous trajectories on
$[0, S]$ whenever $0 < \theta < 1$ and $0 < \sigma < 1$: for `biazarLakeNetwork` with constant
input $c(s) = 1$, $K_0 = 0$, and $K = 0$, the output of `ffmlRaw` blows up like $s^{\sigma - 1}$
as $s \to 0^+$ and is not continuous on $[0, S]$. -/
theorem not_continuousOn_ffmlRaw_biazar {θ σ S : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hS : 0 < S) :
    ¬ ContinuousOn (ffmlRaw biazarLakeNetwork (fun _ ↦ 1) θ σ S hS.le 0 0) (Set.Icc 0 S) := by
  intro hcont
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hab : 0 < abConst θ := abConst_pos hθ0.le hθ1.le
  have hGθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ0
  let A : ℝ := (1 - θ) * σ / abConst θ
  have hA : 0 < A := div_pos (mul_pos (sub_pos.mpr hθ1) hσ0) hab
  have hlim : Filter.Tendsto (fun s : ℝ ↦ A * s ^ (σ - 1)) (𝓝[>] 0) Filter.atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hσ1)).const_mul_atTop hA
  have hleS : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ S :=
    Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hS)) fun _ hs ↦ hs.le
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioi 0 ∧ s ≤ S ∧ M < A * s ^ (σ - 1) :=
    eventually_mem_nhdsWithin.and (hleS.and (hlim.eventually_gt_atTop M))
  obtain ⟨s, hs_pos, hs_lt, hs_big⟩ := hev.exists
  have hle : A * s ^ (σ - 1) ≤
      ‖ffmlRaw biazarLakeNetwork (fun _ ↦ 1) θ σ S hS.le 0 0 s‖ := by
    have hrhs : ∀ w : ℝ, biazarLakeNetwork.rhs (fun _ ↦ 1) w (0 : LakeState) = lakeVec 1 0 0 :=
      fun w ↦ by
        ext i; fin_cases i <;>
          simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
            LakeNetwork.rhs₃_def]
    have h0 : (ffmlRaw biazarLakeNetwork (fun _ ↦ 1) θ σ S hS.le 0 0 s) 0 =
        (θ * σ / (abConst θ * Real.Gamma θ)) *
          (∫ w in (0 : ℝ)..s, w ^ (σ - 1) * (s - w) ^ (θ - 1)) + A * s ^ (σ - 1) := by
      rw [ffmlRaw_def, zero_add, ffmlIntegral_def]
      simp only [ContinuousMap.zero_apply, hrhs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        lakeVec_zero]
      rw [intervalIntegral.integral_smul_const, PiLp.smul_apply, smul_eq_mul, lakeVec_zero]
      simp only [A]; ring
    have hint_nn : 0 ≤ (θ * σ / (abConst θ * Real.Gamma θ)) *
        (∫ w in (0 : ℝ)..s, w ^ (σ - 1) * (s - w) ^ (θ - 1)) := by
      refine mul_nonneg (div_nonneg (mul_nonneg hθ0.le hσ0.le) (mul_pos hab hGθ).le) ?_
      rw [intervalIntegral.integral_of_le hs_pos.le]
      exact setIntegral_nonneg measurableSet_Ioc fun w hw ↦
        mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)
    calc A * s ^ (σ - 1)
        ≤ |(ffmlRaw biazarLakeNetwork (fun _ ↦ 1) θ σ S hS.le 0 0 s) 0| := by
          have hnn : 0 ≤ A * s ^ (σ - 1) := mul_nonneg hA.le (Real.rpow_nonneg hs_pos.le _)
          rw [h0, abs_of_nonneg (add_nonneg hint_nn hnn)]
          linarith
      _ ≤ ‖ffmlRaw biazarLakeNetwork (fun _ ↦ 1) θ σ S hS.le 0 0 s‖ :=
          abs_apply_le_norm_lakeState _ 0
  linarith [hM s ⟨hs_pos.le, hs_lt⟩]

/-- Counterexample witnessing that `ffmlCoeff θ σ S` fails to bound `ffmlIntegral` on
$[0, S]$ when $0 < \theta < 1$ and $0 < \sigma < 1$: at $\theta = \sigma = 1/2$ and $S = 2$,
evaluating `ffmlIntegral` on the constant unit function at $s = 1 \in [0, 2]$ strictly exceeds
`ffmlCoeff (1/2) (1/2) 2`. -/
theorem ffmlIntegral_half_gt_ffmlCoeff :
    ffmlCoeff (1 / 2) (1 / 2) 2 < ffmlIntegral (1 / 2) (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 := by
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : 0 < abConst (1 / 2) := abConst_pos hθ0.le (by norm_num)
  have hG : Real.Gamma (1 / 2) = √Real.pi := Real.Gamma_one_half_eq
  have hint : ∫ w in (0 : ℝ)..1, w ^ ((1 / 2 : ℝ) - 1) * (1 - w) ^ ((1 / 2 : ℝ) - 1) =
      Real.pi := by
    rw [integral_rpow_mul_sub_rpow_eq_gamma hθ0 hθ0 zero_lt_one]
    norm_num [hG, Real.mul_self_sqrt Real.pi_pos.le]
  have hLHS : ffmlCoeff (1 / 2) (1 / 2) 2 =
      ((1 / 4) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) + (1 / 4) * √Real.pi) / abConst (1 / 2) := by
    rw [ffmlCoeff_def]; norm_num [hG]; ring
  have hRHS : ffmlIntegral (1 / 2) (1 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 =
      ((1 / 4) + (1 / 4) * √Real.pi) / abConst (1 / 2) := by
    rw [ffmlIntegral_def]
    simp only [smul_eq_mul, mul_one]
    rw [hint]
    have hsqrt_sq : Real.pi / √Real.pi = √Real.pi := by
      rw [div_eq_iff (Real.sqrt_pos.mpr Real.pi_pos).ne', Real.mul_self_sqrt Real.pi_pos.le]
    norm_num [hG]
    calc (1 / 4 : ℝ) / (abConst (1 / 2) * √Real.pi) * Real.pi + (1 / 4 : ℝ) / abConst (1 / 2)
        = (1 / 4 : ℝ) * (Real.pi / √Real.pi) / abConst (1 / 2) + (1 / 4 : ℝ) / abConst (1 / 2) := by
          ring
      _ = ((1 / 4 : ℝ) + (1 / 4 : ℝ) * √Real.pi) / abConst (1 / 2) := by
          rw [hsqrt_sq]; ring
  rw [hLHS, hRHS, div_lt_div_iff_of_pos_right hab]
  have h2pow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (by
      rw [← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt (by norm_num))
  linarith

end FractalOperators

end Papers.arxiv_2406_12856
