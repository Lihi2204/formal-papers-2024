module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanwei Zhang, Jamie Evans, Jingge Zhu,
   "Power Allocation for Compute-and-Forward over Fading Channels", arXiv:2411.09866 (v1),
   https://arxiv.org/abs/2411.09866v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09866.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Continuous-Channel Compute-and-Forward Problem Definitions

Core definitions and basic API for Section IV ("Continuous case", `T_W_Com_v2.tex:750-924`) of
Lanwei Zhang, Jamie Evans, and Jingge Zhu, *Power Allocation for Compute-and-Forward over Fading
Channels* (`arXiv:2411.09866v1`).

## Main declarations

- `Papers.arxiv_2411_09866.contRate`, `Papers.arxiv_2411_09866.contRatePos`: continuous-case
  symmetric unclipped rate $g(\mathbf{h}, x)$ and clipped rate $g^+(\mathbf{h}, x)$
  (`T_W_Com_v2.tex:758-763`).
- `Papers.arxiv_2411_09866.ContinuousFadingModel`,
  `Papers.arxiv_2411_09866.IsFeasibleCP1`, `Papers.arxiv_2411_09866.cp1Obj`,
  `Papers.arxiv_2411_09866.IsOptimalCP1`, `Papers.arxiv_2411_09866.activeDomain`,
  `Papers.arxiv_2411_09866.IsFeasibleCP2`, `Papers.arxiv_2411_09866.cp2Obj`,
  `Papers.arxiv_2411_09866.IsOptimalCP2`: continuous symmetric power allocation problems $CP1$
  (Equation (22)) and $CP2$ (Equation (23)), together with the active domain $\mathcal{D}_A$.
- `Papers.arxiv_2411_09866.goodDomain`, `Papers.arxiv_2411_09866.badDomain`: continuous good
  domain $\mathcal{D}_G$ and bad domain $\mathcal{D}_B$ (`T_W_Com_v2.tex:814`).
- `Papers.arxiv_2411_09866.shapingDomain1`, `Papers.arxiv_2411_09866.shapingDomain2`:
  iterative shaping domains for $O^{(1)}$ and $O^{(2)}$ (Algorithm A4).
- `Papers.arxiv_2411_09866.halfGaussianDomain`, `Papers.arxiv_2411_09866.halfGaussianPDF`,
  `Papers.arxiv_2411_09866.halfGaussianModel`: two-user half-Gaussian domain
  $\mathbb{R}_{\ge 0}^2$, joint density (Equation (29), `T_W_Com_v2.tex:912-914`), and canonical
  `ContinuousFadingModel 2` instance under Lebesgue measure.

## Source correspondence

- Equation (22) `\label{primal_problem_continuous}` (`T_W_Com_v2.tex:756-763`): `contRate`,
  `contRatePos`, `ContinuousFadingModel`, `IsFeasibleCP1`, `cp1Obj`, `IsOptimalCP1`,
  `activeDomain`.
- Equation (23) `\label{primal_problem_convex_continuous}` (`T_W_Com_v2.tex:764-772`):
  `IsFeasibleCP2`, `cp2Obj`, `IsOptimalCP2`.
- Good and bad domains (`T_W_Com_v2.tex:814`): `goodDomain`, `badDomain`.
- Algorithm A4 `\label{algo_iter_order_c}` (`T_W_Com_v2.tex:862-883`): `shapingDomain1`,
  `shapingDomain2`.
- Equation (29) (`T_W_Com_v2.tex:912-914`): `halfGaussianDomain`, `halfGaussianPDF`,
  `halfGaussianModel`.

## Formalization Notes

None in this module (see `Papers.arxiv_2411_09866.ContinuousCase` and `README.md` for Equation
(28)).
-/

@[expose] public section

namespace Papers.arxiv_2411_09866

open MeasureTheory Real Set
open scoped InnerProductSpace BigOperators

section ContinuousProblemFormulation

variable {L : ℕ}

/-- Continuous-case symmetric unclipped computation rate
$g(\mathbf{h}, x) = \frac{1}{2}\log_2 \frac{1 + \|\mathbf{h}\|^2 x}{\|\mathbf{a}\|^2 +
\epsilon(\mathbf{h}) x}$ (`T_W_Com_v2.tex:763`). -/
noncomputable def contRate (a h : Vec L) (x : ℝ) : ℝ :=
  rawRateSym h a x

theorem contRate_def (a h : Vec L) (x : ℝ) :
    contRate a h x = rawRateSym h a x := rfl

theorem contRate_eq_half_logb (a h : Vec L) (x : ℝ) :
    contRate a h x =
      (1 / 2 : ℝ) * Real.logb 2 ((1 + x * ‖h‖ ^ 2) / (‖a‖ ^ 2 + x * misalignment h a)) := rfl

@[simp]
theorem contRate_zero (a h : Vec L) :
    contRate a h 0 = (1 / 2 : ℝ) * Real.logb 2 ((‖a‖ ^ 2)⁻¹) :=
  rawRateSym_zero h a

theorem contRate_zero_nonpos {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) (h : Vec L) :
    contRate a h 0 ≤ 0 :=
  rawRateSym_zero_nonpos h ha

/-- Continuous-case symmetric clipped computation rate
$g^+(\mathbf{h}, x) = \max(0, g(\mathbf{h}, x))$ (`T_W_Com_v2.tex:758, 763`). -/
noncomputable def contRatePos (a h : Vec L) (x : ℝ) : ℝ :=
  posPart (contRate a h x)

theorem contRatePos_def (a h : Vec L) (x : ℝ) :
    contRatePos a h x = posPart (contRate a h x) := rfl

theorem contRatePos_eq_compRateSym (a h : Vec L) (x : ℝ) :
    contRatePos a h x = compRateSym h a x := rfl

@[simp]
theorem contRatePos_nonneg (a h : Vec L) (x : ℝ) :
    0 ≤ contRatePos a h x :=
  posPart_nonneg _

theorem contRatePos_zero_eq_zero {a : Vec L} (ha : 1 ≤ ‖a‖ ^ 2) (h : Vec L) :
    contRatePos a h 0 = 0 :=
  compRateSym_zero_eq_zero h ha

/-- Continuous fading channel model for symmetric power allocation (`T_W_Com_v2.tex:755-763`). -/
structure ContinuousFadingModel (L : ℕ) where
  /-- Reference measure on $\mathbb{R}^L$ (e.g. Lebesgue measure $d\mathbf{h}$). -/
  μ : Measure (Vec L)
  /-- Support domain $\mathcal{D}(\mathbf{h}) \subseteq \mathbb{R}^L$ of the channel state
  vector. -/
  D : Set (Vec L)
  /-- Probability density function $f(\mathbf{h})$ of the channel state vector. -/
  f : Vec L → ℝ
  /-- Predetermined integer decoding coefficient vector $\mathbf{a} \in \mathbb{R}^L$. -/
  a : Vec L
  /-- Average transmission power constraint $\bar{P}$. -/
  Pbar : ℝ
  /-- The support domain $\mathcal{D}(\mathbf{h})$ is measurable. -/
  measurableSet_D : MeasurableSet D
  /-- The probability density function $f(\mathbf{h})$ is non-negative on $\mathcal{D}$. -/
  f_nonneg : ∀ h ∈ D, 0 ≤ f h
  /-- The predetermined integer decoding vector satisfies $\|\mathbf{a}\|^2 \ge 1$. -/
  one_le_norm_a_sq : 1 ≤ ‖a‖ ^ 2
  /-- The average power constraint is non-negative. -/
  Pbar_nonneg : 0 ≤ Pbar

namespace ContinuousFadingModel

variable (model : ContinuousFadingModel L)

theorem a_ne_zero : model.a ≠ 0 := by
  intro ha
  have h0 : ‖model.a‖ ^ 2 = 0 := by simp [ha]
  linarith [model.one_le_norm_a_sq]

theorem norm_a_sq_pos : 0 < ‖model.a‖ ^ 2 :=
  lt_of_lt_of_le zero_lt_one model.one_le_norm_a_sq

end ContinuousFadingModel

/-- Feasibility of a power allocation policy $P : \mathbb{R}^L \to \mathbb{R}$ for continuous
problem $CP1$ (Equation (29), `T_W_Com_v2.tex:756-762`):
$P(\mathbf{h}) \ge 0$ on $\mathcal{D}(\mathbf{h})$ and
$\int_{\mathcal{D}(\mathbf{h})} P(\mathbf{h}) f(\mathbf{h}) \, d\mathbf{h} \le \bar{P}$, together
with integrability of the weighted power and computation rate on $\mathcal{D}(\mathbf{h})$. -/
structure IsFeasibleCP1 (model : ContinuousFadingModel L) (P : Vec L → ℝ) : Prop where
  /-- Non-negativity $P(\mathbf{h}) \ge 0$ for all $\mathbf{h} \in \mathcal{D}(\mathbf{h})$. -/
  nonneg : ∀ h ∈ model.D, 0 ≤ P h
  /-- Integrability of $P(\mathbf{h}) f(\mathbf{h})$ on $\mathcal{D}(\mathbf{h})$. -/
  integrable_power : IntegrableOn (fun h ↦ P h * model.f h) model.D model.μ
  /-- Integrability of $g^+(\mathbf{h}, P(\mathbf{h})) f(\mathbf{h})$ on
  $\mathcal{D}(\mathbf{h})$. -/
  integrable_rate : IntegrableOn (fun h ↦ contRatePos model.a h (P h) * model.f h) model.D model.μ
  /-- Average power constraint
  $\int_{\mathcal{D}(\mathbf{h})} P(\mathbf{h}) f(\mathbf{h}) \, d\mathbf{h} \le \bar{P}$. -/
  avg_power_le : (∫ h in model.D, P h * model.f h ∂model.μ) ≤ model.Pbar

theorem isFeasibleCP1_zero (model : ContinuousFadingModel L) :
    IsFeasibleCP1 model (fun _ ↦ 0) where
  nonneg _ _ := le_rfl
  integrable_power := by simp
  integrable_rate := by
    simp [contRatePos_zero_eq_zero model.one_le_norm_a_sq]
  avg_power_le := by simp [model.Pbar_nonneg]

/-- Objective function
$\int_{\mathcal{D}(\mathbf{h})} g^+(\mathbf{h}, P(\mathbf{h})) f(\mathbf{h}) \, d\mathbf{h}$ of
continuous problem $CP1$ (Equation (29),
`T_W_Com_v2.tex:758`). -/
noncomputable def cp1Obj (model : ContinuousFadingModel L) (P : Vec L → ℝ) : ℝ :=
  ∫ h in model.D, contRatePos model.a h (P h) * model.f h ∂model.μ

theorem cp1Obj_nonneg (model : ContinuousFadingModel L) (P : Vec L → ℝ) :
    0 ≤ cp1Obj model P := by
  unfold cp1Obj
  exact setIntegral_nonneg model.measurableSet_D fun h hh ↦
    mul_nonneg (contRatePos_nonneg model.a h (P h)) (model.f_nonneg h hh)

@[simp]
theorem cp1Obj_zero (model : ContinuousFadingModel L) :
    cp1Obj model (fun _ ↦ 0) = 0 := by
  unfold cp1Obj
  simp [contRatePos_zero_eq_zero model.one_le_norm_a_sq]

/-- Global optimality of a power allocation policy $P^*$ for continuous problem $CP1$
(Equation (29), `T_W_Com_v2.tex:756-762`). -/
def IsOptimalCP1 (model : ContinuousFadingModel L) (Pstar : Vec L → ℝ) : Prop :=
  IsFeasibleCP1 model Pstar ∧
    ∀ P : Vec L → ℝ, IsFeasibleCP1 model P → cp1Obj model P ≤ cp1Obj model Pstar

/-- Active domain $\mathcal{D}_A = \{ \mathbf{h} \in \mathcal{D}(\mathbf{h}) \mid
P(\mathbf{h}) > 0 \}$ of a continuous power policy $P$ (`T_W_Com_v2.tex:763`). -/
def activeDomain (D : Set (Vec L)) (P : Vec L → ℝ) : Set (Vec L) :=
  {h ∈ D | 0 < P h}

@[simp]
theorem mem_activeDomain_iff (D : Set (Vec L)) (P : Vec L → ℝ) (h : Vec L) :
    h ∈ activeDomain D P ↔ h ∈ D ∧ 0 < P h := Iff.rfl

theorem activeDomain_subset (D : Set (Vec L)) (P : Vec L → ℝ) :
    activeDomain D P ⊆ D :=
  fun _ hh ↦ hh.1

theorem eq_zero_of_mem_diff_activeDomain {D : Set (Vec L)} {P : Vec L → ℝ}
    (hnonneg : ∀ h ∈ D, 0 ≤ P h) {h : Vec L} (hh : h ∈ D \ activeDomain D P) :
    P h = 0 := by
  have hD : h ∈ D := hh.1
  have hnot : ¬(h ∈ D ∧ 0 < P h) := hh.2
  have hle : P h ≤ 0 := not_lt.mp fun hpos ↦ hnot ⟨hD, hpos⟩
  exact le_antisymm hle (hnonneg h hD)

@[simp]
theorem activeDomain_zero (D : Set (Vec L)) :
    activeDomain D (fun _ ↦ (0 : ℝ)) = ∅ := by
  ext h
  simp

/-- Feasibility of a power allocation policy $P : \mathbb{R}^L \to \mathbb{R}$ on support domain
$\mathcal{D}_S \subseteq \mathbb{R}^L$ for simplified convex problem $CP2$ (Equation (30),
`T_W_Com_v2.tex:766-772`). -/
structure IsFeasibleCP2 (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (P : Vec L → ℝ) : Prop where
  /-- Non-negativity $P(\mathbf{h}) \ge 0$ for all $\mathbf{h} \in \mathcal{D}_S$. -/
  nonneg : ∀ h ∈ DS, 0 ≤ P h
  /-- Integrability of $P(\mathbf{h}) f(\mathbf{h})$ on $\mathcal{D}_S$. -/
  integrable_power : IntegrableOn (fun h ↦ P h * model.f h) DS model.μ
  /-- Integrability of $g(\mathbf{h}, P(\mathbf{h})) f(\mathbf{h})$ on $\mathcal{D}_S$. -/
  integrable_rate : IntegrableOn (fun h ↦ contRate model.a h (P h) * model.f h) DS model.μ
  /-- Average power constraint
  $\int_{\mathcal{D}_S} P(\mathbf{h}) f(\mathbf{h}) \, d\mathbf{h} \le \bar{P}$. -/
  avg_power_le : (∫ h in DS, P h * model.f h ∂model.μ) ≤ model.Pbar

/-- Objective function
$\int_{\mathcal{D}_S} g(\mathbf{h}, P(\mathbf{h})) f(\mathbf{h}) \, d\mathbf{h}$ of simplified
continuous problem $CP2$ on support domain $\mathcal{D}_S$ (Equation (30), `T_W_Com_v2.tex:768`). -/
noncomputable def cp2Obj (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (P : Vec L → ℝ) : ℝ :=
  ∫ h in DS, contRate model.a h (P h) * model.f h ∂model.μ

/-- Global optimality of a power allocation policy $P^\star$ on support domain $\mathcal{D}_S$ for
continuous problem $CP2$ (Equation (30),
`T_W_Com_v2.tex:766-772`). -/
def IsOptimalCP2 (model : ContinuousFadingModel L) (DS : Set (Vec L))
    (Pstar : Vec L → ℝ) : Prop :=
  IsFeasibleCP2 model DS Pstar ∧
    ∀ P : Vec L → ℝ, IsFeasibleCP2 model DS P → cp2Obj model DS P ≤ cp2Obj model DS Pstar

end ContinuousProblemFormulation

section GoodAndBadDomains

variable {L : ℕ}

/-- Continuous good domain
$\mathcal{D}_G = \{ \mathbf{h} \in \mathcal{D}(\mathbf{h}) \mid
\|\mathbf{h}\|^2 > \epsilon(\mathbf{h}) \}$ (`T_W_Com_v2.tex:814`). -/
def goodDomain (model : ContinuousFadingModel L) : Set (Vec L) :=
  {h ∈ model.D | misalignment h model.a < ‖h‖ ^ 2}

@[simp]
theorem mem_goodDomain_iff (model : ContinuousFadingModel L) (h : Vec L) :
    h ∈ goodDomain model ↔ h ∈ model.D ∧ misalignment h model.a < ‖h‖ ^ 2 := Iff.rfl

theorem goodDomain_subset (model : ContinuousFadingModel L) :
    goodDomain model ⊆ model.D :=
  fun _ hh ↦ hh.1

/-- Continuous bad domain
$\mathcal{D}_B = \{ \mathbf{h} \in \mathcal{D}(\mathbf{h}) \mid
\|\mathbf{h}\|^2 \le \epsilon(\mathbf{h}) \}$ (`T_W_Com_v2.tex:814`). -/
def badDomain (model : ContinuousFadingModel L) : Set (Vec L) :=
  {h ∈ model.D | ‖h‖ ^ 2 ≤ misalignment h model.a}

@[simp]
theorem mem_badDomain_iff (model : ContinuousFadingModel L) (h : Vec L) :
    h ∈ badDomain model ↔ h ∈ model.D ∧ ‖h‖ ^ 2 ≤ misalignment h model.a := Iff.rfl

theorem badDomain_subset (model : ContinuousFadingModel L) :
    badDomain model ⊆ model.D :=
  fun _ hh ↦ hh.1

theorem disjoint_goodDomain_badDomain (model : ContinuousFadingModel L) :
    Disjoint (goodDomain model) (badDomain model) := by
  rw [Set.disjoint_left]
  intro h hgood hbad
  exact not_le_of_gt hgood.2 hbad.2

theorem goodDomain_union_badDomain (model : ContinuousFadingModel L) :
    goodDomain model ∪ badDomain model = model.D := by
  ext h
  simp only [Set.mem_union, mem_goodDomain_iff, mem_badDomain_iff]
  constructor
  · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
  · intro hD
    rcases lt_or_ge (misalignment h model.a) (‖h‖ ^ 2) with hlt | hge
    · exact Or.inl ⟨hD, hlt⟩
    · exact Or.inr ⟨hD, hge⟩

theorem h_ne_zero_of_mem_goodDomain {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ goodDomain model) :
    h ≠ 0 := by
  rintro rfl
  have hlt := hh.2
  simp at hlt

theorem norm_sq_sub_misalignment_pos_of_mem_goodDomain {model : ContinuousFadingModel L}
    {h : Vec L} (hh : h ∈ goodDomain model) :
    0 < ‖h‖ ^ 2 - misalignment h model.a :=
  sub_pos.mpr hh.2

theorem inner_ne_zero_of_mem_goodDomain {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ goodDomain model) :
    ⟪h, model.a⟫_ℝ ≠ 0 := by
  intro hinner
  have hlt := hh.2
  rw [misalignment_def, hinner] at hlt
  have hh_sq : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
  have ha_sq : 1 ≤ ‖model.a‖ ^ 2 := model.one_le_norm_a_sq
  nlinarith

theorem inner_sq_pos_of_mem_goodDomain {model : ContinuousFadingModel L} {h : Vec L}
    (hh : h ∈ goodDomain model) :
    0 < ⟪h, model.a⟫_ℝ ^ 2 :=
  sq_pos_of_ne_zero (inner_ne_zero_of_mem_goodDomain hh)

end GoodAndBadDomains

section ShapingDomainsAndHalfGaussian

variable {L : ℕ}

/-- Continuous iterative shaping domain for ordering criterion
$O^{(1)}(\mathbf{h}) = \|\mathbf{h}\|^2 - \epsilon(\mathbf{h})$ with shaping threshold $C_t$
(Algorithm A4, `T_W_Com_v2.tex:863-883`):
$$\mathcal{D}_S^{(1)}(C_t) = \{ \mathbf{h} \in \mathcal{D}(\mathbf{h}) \mid
\|\mathbf{h}\|^2 - \epsilon(\mathbf{h}) > C_t \}.$$ -/
def shapingDomain1 (model : ContinuousFadingModel L) (Ct : ℝ) : Set (Vec L) :=
  {h ∈ model.D | Ct < ‖h‖ ^ 2 - misalignment h model.a}

@[simp]
theorem mem_shapingDomain1_iff (model : ContinuousFadingModel L) (Ct : ℝ) (h : Vec L) :
    h ∈ shapingDomain1 model Ct ↔ h ∈ model.D ∧ Ct < ‖h‖ ^ 2 - misalignment h model.a :=
  Iff.rfl

theorem shapingDomain1_subset (model : ContinuousFadingModel L) (Ct : ℝ) :
    shapingDomain1 model Ct ⊆ model.D :=
  fun _ hh ↦ hh.1

/-- At initial threshold $C_t = 0$, the first iterative shaping domain $\mathcal{D}_S^{(1)}(0)$
coincides with the good domain $\mathcal{D}_G$ (Algorithm A4, `T_W_Com_v2.tex:873-876`). -/
@[simp]
theorem shapingDomain1_zero_eq_goodDomain (model : ContinuousFadingModel L) :
    shapingDomain1 model 0 = goodDomain model := by
  ext h
  simp [shapingDomain1, goodDomain, sub_pos]

theorem shapingDomain1_subset_goodDomain {model : ContinuousFadingModel L} {Ct : ℝ}
    (hCt : 0 ≤ Ct) :
    shapingDomain1 model Ct ⊆ goodDomain model := by
  intro h hh
  exact ⟨hh.1, by linarith [hh.2]⟩

/-- Increasing the shaping parameter $C_t$ shrinks the shaping domain $\mathcal{D}_S^{(1)}(C_t)$
(`T_W_Com_v2.tex:863-880`). -/
theorem shapingDomain1_antitone (model : ContinuousFadingModel L) :
    Antitone (shapingDomain1 model) := by
  intro c1 c2 hle h hh
  exact ⟨hh.1, lt_of_le_of_lt hle hh.2⟩

/-- Continuous iterative shaping domain for ordering criterion
$O^{(2)}(\mathbf{h}) = \|\mathbf{h}\|^2 / \epsilon(\mathbf{h})$ with shaping threshold $C_t$
(Algorithm A4, `T_W_Com_v2.tex:863-883`), cleared of $\epsilon = 0$
division so every nonzero collinear channel ($\epsilon(\mathbf{h}) = 0$, $O^{(2)} = +\infty$)
belongs to $\mathcal{D}_S^{(2)}(C_t)$ while $\mathbf{h} = 0$ is excluded:
$$\mathcal{D}_S^{(2)}(C_t) = \{ \mathbf{h} \in \mathcal{D}(\mathbf{h}) \mid
C_t \cdot \epsilon(\mathbf{h}) < \|\mathbf{h}\|^2 \}.$$ -/
def shapingDomain2 (model : ContinuousFadingModel L) (Ct : ℝ) : Set (Vec L) :=
  {h ∈ model.D | Ct * misalignment h model.a < ‖h‖ ^ 2}

@[simp]
theorem mem_shapingDomain2_iff (model : ContinuousFadingModel L) (Ct : ℝ) (h : Vec L) :
    h ∈ shapingDomain2 model Ct ↔ h ∈ model.D ∧ Ct * misalignment h model.a < ‖h‖ ^ 2 :=
  Iff.rfl

theorem shapingDomain2_subset (model : ContinuousFadingModel L) (Ct : ℝ) :
    shapingDomain2 model Ct ⊆ model.D :=
  fun _ hh ↦ hh.1

/-- Nonzero channel vectors collinear with $\mathbf{a}$ ($\epsilon(\mathbf{h}) = 0$) lie in
$\mathcal{D}_S^{(2)}(C_t)$ for every finite threshold $C_t \in \mathbb{R}$, while $\mathbf{h} = 0$
is excluded. -/
theorem mem_shapingDomain2_of_collinear {model : ContinuousFadingModel L} {Ct : ℝ} {h : Vec L}
    (hhD : h ∈ model.D) (hh_ne : h ≠ 0) (hcol : AreCollinear h model.a) :
    h ∈ shapingDomain2 model Ct := by
  refine ⟨hhD, ?_⟩
  rw [(misalignment_eq_zero_iff h model.a_ne_zero).mpr hcol, mul_zero]
  exact sq_pos_of_pos (norm_pos_iff.mpr hh_ne)

theorem zero_notMem_shapingDomain2 (model : ContinuousFadingModel L) (Ct : ℝ) :
    (0 : Vec L) ∉ shapingDomain2 model Ct := by
  simp [shapingDomain2, misalignment_def]

/-- Increasing the shaping parameter $C_t$ shrinks the shaping domain $\mathcal{D}_S^{(2)}(C_t)$
(`T_W_Com_v2.tex:863-880`). -/
theorem shapingDomain2_antitone (model : ContinuousFadingModel L) :
    Antitone (shapingDomain2 model) := by
  intro c1 c2 hle h hh
  exact ⟨hh.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (misalignment_nonneg h model.a)) hh.2⟩

/-- Two-user half-Gaussian support domain $\mathbb{R}_{\ge 0}^2$
(`T_W_Com_v2.tex:912-914`). -/
def halfGaussianDomain : Set (Vec 2) :=
  {h : Vec 2 | 0 ≤ h.ofLp 0 ∧ 0 ≤ h.ofLp 1}

@[simp]
theorem mem_halfGaussianDomain_iff (h : Vec 2) :
    h ∈ halfGaussianDomain ↔ 0 ≤ h.ofLp 0 ∧ 0 ≤ h.ofLp 1 := Iff.rfl

theorem measurableSet_halfGaussianDomain : MeasurableSet halfGaussianDomain := by
  have h0 : IsClosed {h : Vec 2 | (0 : ℝ) ≤ h.ofLp 0} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : IsClosed {h : Vec 2 | (0 : ℝ) ≤ h.ofLp 1} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  exact (h0.inter h1).measurableSet

/-- Two-user half-Gaussian joint probability density function on $\mathbb{R}_{\ge 0}^2$
(Equation (36), `T_W_Com_v2.tex:912-914`):
$$f(h_1, h_2) = \frac{2}{\pi} e^{-\frac{h_1^2 + h_2^2}{2}}.$$ -/
noncomputable def halfGaussianPDF (h : Vec 2) : ℝ :=
  (2 / Real.pi) * Real.exp (-((h.ofLp 0) ^ 2 + (h.ofLp 1) ^ 2) / 2)

theorem halfGaussianPDF_def (h : Vec 2) :
    halfGaussianPDF h =
      (2 / Real.pi) * Real.exp (-((h.ofLp 0) ^ 2 + (h.ofLp 1) ^ 2) / 2) := rfl

theorem halfGaussianPDF_pos (h : Vec 2) : 0 < halfGaussianPDF h := by
  unfold halfGaussianPDF
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp (-((h.ofLp 0) ^ 2 + (h.ofLp 1) ^ 2) / 2) := Real.exp_pos _
  positivity

theorem halfGaussianPDF_nonneg (h : Vec 2) : 0 ≤ halfGaussianPDF h :=
  le_of_lt (halfGaussianPDF_pos h)

/-- Euclidean-norm representation of the two-user half-Gaussian density:
$f(\mathbf{h}) = \frac{2}{\pi} \exp(-\|\mathbf{h}\|^2 / 2)$ (`T_W_Com_v2.tex:912-914`). -/
theorem halfGaussianPDF_eq_exp_norm_sq (h : Vec 2) :
    halfGaussianPDF h = (2 / Real.pi) * Real.exp (-‖h‖ ^ 2 / 2) := by
  unfold halfGaussianPDF
  congr 2
  rw [norm_sq_eq_sum, Fin.sum_univ_two]

/-- Symmetry of the two-user half-Gaussian density under swapping user $1$ and user $2$. -/
@[simp]
theorem halfGaussianPDF_swapUsersVec (h : Vec 2) :
    halfGaussianPDF (swapUsersVec h) = halfGaussianPDF h := by
  rw [halfGaussianPDF_eq_exp_norm_sq, halfGaussianPDF_eq_exp_norm_sq, norm_swapUsersVec]

/-- Two-user half-Gaussian continuous fading channel model with $\mathbf{a} = (1, 1)^T$ and
Lebesgue reference measure (Equation (36), `T_W_Com_v2.tex:912-915`). -/
noncomputable def halfGaussianModel (Pbar : ℝ) (hPbar : 0 ≤ Pbar) : ContinuousFadingModel 2 where
  μ := MeasureTheory.volume
  D := halfGaussianDomain
  f := halfGaussianPDF
  a := onesVec 2
  Pbar := Pbar
  measurableSet_D := measurableSet_halfGaussianDomain
  f_nonneg h _ := halfGaussianPDF_nonneg h
  one_le_norm_a_sq := by
    rw [norm_sq_eq_sum, Fin.sum_univ_two]
    norm_num [onesVec_apply]
  Pbar_nonneg := hPbar

end ShapingDomainsAndHalfGaussian

end Papers.arxiv_2411_09866
