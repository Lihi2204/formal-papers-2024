module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roman Vershynin, "Are most Boolean functions determined by low frequencies?", arXiv:2401.13143,
https://arxiv.org/abs/2401.13143 (2024-01-23). Original paper copyright (c) 2024 Roman
Vershynin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Geometry.HyperplaneArrangement.Zuev
public import Papers.arxiv_2401_13143.Defs

/-!
# Low-Frequency Orthogonal Subspace, Sign Patterns, and Resilience

Formalization of Sections 3.1–3.3 of Roman Vershynin,
"Are most Boolean functions determined by low frequencies?" (`arXiv:2401.13143`):

1. **Section 3.1 — Low-frequency orthogonal subspace $\mathcal{H}$ and sign patterns**:
   Walsh vectors `BooleanCube.walshVec`, the low-frequency span `BooleanCube.lowFreqSubspace`,
   its orthogonal complement `BooleanCube.lowFreqOrthSubspace`,
   Fourier-coefficient characterization `BooleanCube.mem_lowFreqOrthSubspace_iff`, involutivity
   `BooleanCube.orthogonal_lowFreqOrthSubspace_eq`, sign-pattern function `BooleanCube.signPattern`,
   and Lemma 3.1 (`BooleanCube.isNonUniqueBoolFun_of_signPattern`,
   `BooleanCube.isNonUniqueBoolFun_signPattern_of_ne_zero`).
2. **Section 3.2 — Hyperplane arrangement of projected evaluation vectors**:
   evaluation basis vectors `BooleanCube.evalVec`, orthogonal projections onto $\mathcal{H}$
   `BooleanCube.projEval`, inner-product and diagonal evaluation formulas
   (`BooleanCube.inner_projEval_right`, `BooleanCube.projEval_apply_self`,
   `BooleanCube.projEval_ne_zero`), the central arrangement `BooleanCube.projArrangement`,
   injections from arrangement regions and connected components into non-unique Boolean functions
   (`BooleanCube.faceOfDimToNonUniqueBoolFunEmb`,
   `BooleanCube.connectedComponentsToNonUniqueBoolFunEmb`), and the resilience lower bound
   `BooleanCube.card_resilient_le_nonUniqueBoolFun`.
3. **Section 3.3 — Low-frequency Walsh vector `wVec` and necessary condition for non-resilience**:
   the truncated Walsh vector `BooleanCube.wVec`, dimension count
   `BooleanCube.card_sub_card_le_eq_sum_choose`, Euclidean norm formulas
   (`BooleanCube.norm_wVec_sq`, `BooleanCube.norm_wVec`), and the strengthened necessary condition
   for non-resilience `BooleanCube.resilience_necessary`.
4. **Concrete witness**: `BooleanCube.signPatterns_witness_p3_d1` on $p = 3, d = 1$.

## Main declarations

- `BooleanCube.walshVec`, `BooleanCube.inner_walshVec_walshVec`, `BooleanCube.lowFreqSubspace`,
  `BooleanCube.walshVec_mem_lowFreqSubspace`, `BooleanCube.lowFreqOrthSubspace`,
  `BooleanCube.mem_lowFreqOrthSubspace_iff`, `BooleanCube.orthogonal_lowFreqOrthSubspace_eq`.
- `BooleanCube.signPattern`, `BooleanCube.isBoolValued_signPattern`,
  `BooleanCube.isNonUniqueBoolFun_of_signPattern`,
  `BooleanCube.isNonUniqueBoolFun_signPattern_of_ne_zero`.
- `BooleanCube.evalVec`, `BooleanCube.inner_evalVec_right`, `BooleanCube.projEval`,
  `BooleanCube.inner_projEval_right`, `BooleanCube.projEval_apply_self`,
  `BooleanCube.projEval_ne_zero`, `BooleanCube.projArrangement`, `BooleanCube.eval_projArrangement`,
  `BooleanCube.affineHyperplaneSet_projArrangement`, `BooleanCube.isNonzeroAffine_projArrangement`,
  `BooleanCube.faceOfDimToNonUniqueBoolFunEmb`,
  `BooleanCube.faceOfDimToNonUniqueBoolFunEmb_apply_of_mem`,
  `BooleanCube.connectedComponentsToNonUniqueBoolFunEmb`,
  `BooleanCube.connectedComponentsToNonUniqueBoolFunEmb_mk`,
  `BooleanCube.card_faceOfDim_le_nonUniqueBoolFun`,
  `BooleanCube.natCard_connectedComponents_le_nonUniqueBoolFun`,
  `BooleanCube.card_resilient_le_nonUniqueBoolFun`.
- `BooleanCube.wVec`, `BooleanCube.card_sub_card_le_eq_sum_choose`, `BooleanCube.norm_wVec_sq`,
  `BooleanCube.norm_wVec`, `BooleanCube.resilience_necessary`.
- `BooleanCube.signPatterns_witness_p3_d1`.

## Source correspondence

All references are to `nonuniqueness-final.tex` (Section 3):
- Section 3.1 (`\label{s: reduction to sig patterns}`, lines 432–464):
  - Subspace $\mathcal{H}$ `\label{eq: H}` (lines 441–443): `BooleanCube.walshVec`,
    `BooleanCube.lowFreqSubspace`, `BooleanCube.lowFreqOrthSubspace`,
    `BooleanCube.mem_lowFreqOrthSubspace_iff`, `BooleanCube.orthogonal_lowFreqOrthSubspace_eq`.
  - Lemma `\label{lem: H}` (lines 445–457): `BooleanCube.signPattern`,
    `BooleanCube.isBoolValued_signPattern`, `BooleanCube.isNonUniqueBoolFun_of_signPattern`,
    `BooleanCube.isNonUniqueBoolFun_signPattern_of_ne_zero`.
- Section 3.2 (`\label{s: from signs to arrangements}`, lines 465–490):
  - Evaluation vectors and orthogonal projection onto $\mathcal{H}$ (lines 470–489):
    `BooleanCube.evalVec`, `BooleanCube.inner_evalVec_right`, `BooleanCube.projEval`,
    `BooleanCube.inner_projEval_right`, `BooleanCube.projEval_apply_self`,
    `BooleanCube.projEval_ne_zero`, `BooleanCube.projArrangement`,
    `BooleanCube.isNonzeroAffine_projArrangement`, `BooleanCube.faceOfDimToNonUniqueBoolFunEmb`,
    `BooleanCube.connectedComponentsToNonUniqueBoolFunEmb`,
    `BooleanCube.card_resilient_le_nonUniqueBoolFun`.
- Section 3.3 (`\label{s: resilience necessary}`, lines 492–542):
  - Truncated Walsh vectors `\label{eq: Rpd}` (lines 527–531): `BooleanCube.wVec`,
    `BooleanCube.card_sub_card_le_eq_sum_choose`, `BooleanCube.norm_wVec_sq`,
    `BooleanCube.norm_wVec`.
  - Lemma `\label{lem: resilience necessary}` (lines 535–542):
    `BooleanCube.resilience_necessary`.

## Formalization Notes

1. In `nonuniqueness-final.tex` (Section 3.3, lines 535–542), the statement omits $b \ne 0$ (and
   $\langle w(\theta_0), b \rangle = 1$), whereas Section 3.5 divides out $\|b\|_2^2 > 0$.
   `BooleanCube.resilience_necessary` formalizes the strengthened conclusion with
   $\langle w(\theta_0), b \rangle = 1$ and $b \ne 0$, obtained by evaluating the span identity at
   $\theta_0$.
2. In Section 3.1 (`\label{lem: H}`, lines 445–457), the proof requires $h(\theta) \ne 0$
   everywhere (so $f(\theta) = 1 \implies h(\theta) > 0$ and
   $f(\theta) = -1 \implies h(\theta) < 0$), and line 437 prints "same frequencies as $f'$" instead
   of "same frequencies as $f$".
3. In Section 3.2 (`\label{s: from signs to arrangements}`, lines 465–490), the standing
   assumption $d < p$ from line 435 ensures $P_{\mathcal{H}} e_\theta \ne 0$ for all $\theta$.
-/

@[expose] public section

noncomputable section

namespace BooleanCube

open scoped BigOperators Finset InnerProductSpace

private lemma sum_instFintypeBoolCube_eq {p : ℕ} (g : (Fin p → Bool) → ℝ) :
    @Finset.sum (Fin p → Bool) ℝ _
      (@Finset.univ (Fin p → Bool) BooleanFunction.instFintypeBoolCube) g =
      @Finset.sum (Fin p → Bool) ℝ _ (@Finset.univ (Fin p → Bool) Pi.instFintype) g := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube,
    @Finset.mem_univ _ Pi.instFintype]

private lemma sum_apply_euclideanSpace {ι α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) (i : ι) :
    (∑ a ∈ s, f a).ofLp i = ∑ a ∈ s, (f a).ofLp i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Low-Frequency Orthogonal Subspace and Lemma 3.1 (Section 3.1) -/

section SubspaceAndSignPatterns

/-- The Walsh character $\chi_J$ embedded as a vector in `EuclideanSpace ℝ (Fin p → Bool)`. -/
def walshVec {p : ℕ} (J : Finset (Fin p)) : EuclideanSpace ℝ (Fin p → Bool) :=
  WithLp.toLp 2 (BooleanFunction.walshChar J)

/-- Definitional unfolding of `BooleanCube.walshVec`. -/
lemma walshVec_def {p : ℕ} (J : Finset (Fin p)) :
    walshVec J = WithLp.toLp 2 (BooleanFunction.walshChar J) :=
  rfl

/-- Coordinate evaluation of `BooleanCube.walshVec`. -/
@[simp, grind =]
lemma walshVec_apply {p : ℕ} (J : Finset (Fin p)) (θ : Fin p → Bool) :
    walshVec J θ = BooleanFunction.walshChar J θ :=
  rfl

/-- Orthogonality of `BooleanCube.walshVec`:
$\langle w_J, w_{J'} \rangle = 2^p \mathbf{1}_{J = J'}$. -/
theorem inner_walshVec_walshVec {p : ℕ} (J J' : Finset (Fin p)) :
    ⟪walshVec J, walshVec J'⟫_ℝ = if J = J' then (2 : ℝ) ^ p else 0 := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, conj_trivial, walshVec_apply,
    mul_comm (BooleanFunction.walshChar J' _)]
  simpa only [Fintype.card_fin] using BooleanFunction.sum_walshChar_mul_walshChar J J'

/-- Subspace spanned by the Walsh vectors `walshVec J` with $|J| \le d$. -/
def lowFreqSubspace (p d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin p → Bool)) :=
  Submodule.span ℝ {walshVec (p := p) J | (J : Finset (Fin p)) (_ : J.card ≤ d)}

/-- Definitional unfolding of `BooleanCube.lowFreqSubspace`. -/
lemma lowFreqSubspace_def (p d : ℕ) :
    lowFreqSubspace p d =
      Submodule.span ℝ {walshVec (p := p) J | (J : Finset (Fin p)) (_ : J.card ≤ d)} :=
  rfl

/-- Every Walsh vector `walshVec J` with $|J| \le d$ lies in `BooleanCube.lowFreqSubspace p d`. -/
lemma walshVec_mem_lowFreqSubspace {p d : ℕ} {J : Finset (Fin p)} (hJ : J.card ≤ d) :
    walshVec J ∈ lowFreqSubspace p d :=
  Submodule.subset_span ⟨J, hJ, rfl⟩

/-- The low-frequency orthogonal subspace $\mathcal{H} \subseteq L^2(\{0, 1\}^p)$ of functions
orthogonal to all Walsh characters of degree at most $d$. -/
def lowFreqOrthSubspace (p d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin p → Bool)) :=
  (lowFreqSubspace p d)ᗮ

/-- Definitional unfolding of `BooleanCube.lowFreqOrthSubspace`. -/
lemma lowFreqOrthSubspace_def (p d : ℕ) :
    lowFreqOrthSubspace p d = (lowFreqSubspace p d)ᗮ :=
  rfl

/-- Characterization of membership in `BooleanCube.lowFreqOrthSubspace p d`: a vector $h$ belongs
to $\mathcal{H}$ if and only if all Walsh–Fourier coefficients $\widehat{h}(J)$ with $|J| \le d$
vanish. -/
theorem mem_lowFreqOrthSubspace_iff {p d : ℕ} {h : EuclideanSpace ℝ (Fin p → Bool)} :
    h ∈ lowFreqOrthSubspace p d ↔
      ∀ J : Finset (Fin p), J.card ≤ d → BooleanFunction.fourierCoeff h.ofLp J = 0 := by
  rw [lowFreqOrthSubspace_def, lowFreqSubspace_def, Submodule.mem_orthogonal]
  have hinner_eq : ∀ J : Finset (Fin p),
      BooleanFunction.fourierCoeff h.ofLp J = ⟪walshVec J, h⟫_ℝ / (2 : ℝ) ^ p := fun J ↦ by
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, Fintype.card_fin, sum_instFintypeBoolCube_eq,
      PiLp.inner_apply]
    congr 1
  constructor
  · intro hh J hJ
    rw [hinner_eq J, hh (walshVec J) (Submodule.subset_span ⟨J, hJ, rfl⟩), zero_div]
  · intro hfc v hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨J, hJ, rfl⟩ := hx
      have h0 := hfc J hJ
      rw [hinner_eq J, div_eq_zero_iff] at h0
      exact h0.resolve_right (by positivity)
    | zero => exact inner_zero_left h
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul r x _ hx => rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]

/-- Double orthogonal complement identity $\mathcal{H}^\perp = \mathrm{lowFreqSubspace}\,p\,d$. -/
theorem orthogonal_lowFreqOrthSubspace_eq (p d : ℕ) :
    (lowFreqOrthSubspace p d)ᗮ = lowFreqSubspace p d := by
  rw [lowFreqOrthSubspace_def, Submodule.orthogonal_orthogonal]

/-- Sign pattern $\theta \mapsto \mathbf{1}_{h(\theta) > 0} - \mathbf{1}_{h(\theta) \le 0}$
associated to a real-valued function $h$ on $\{0, 1\}^p$. -/
def signPattern {p : ℕ} (h : (Fin p → Bool) → ℝ) : (Fin p → Bool) → ℝ :=
  fun θ ↦ if 0 < h θ then 1 else -1

/-- Definitional unfolding of `BooleanCube.signPattern`. -/
lemma signPattern_def {p : ℕ} (h : (Fin p → Bool) → ℝ) :
    signPattern h = fun θ ↦ if 0 < h θ then 1 else -1 :=
  rfl

/-- Pointwise evaluation of `BooleanCube.signPattern`. -/
@[simp, grind =]
lemma signPattern_apply {p : ℕ} (h : (Fin p → Bool) → ℝ) (θ : Fin p → Bool) :
    signPattern h θ = if 0 < h θ then 1 else -1 :=
  rfl

/-- Every `BooleanCube.signPattern h` takes values in $\{1, -1\}$. -/
lemma isBoolValued_signPattern {p : ℕ} (h : (Fin p → Bool) → ℝ) :
    BooleanFunction.IsBoolValued (signPattern h) := by
  intro θ
  dsimp only [signPattern]
  split_ifs <;> simp

/-- **Non-uniqueness from strict sign agreement with $\mathcal{H}$**: if $h \in \mathcal{H}$ and
$f : \{0, 1\}^p \to \{1, -1\}$ satisfies $h(\theta) > 0$ when $f(\theta) = 1$ and $h(\theta) < 0$
when $f(\theta) = -1$, then $f' = f - \varepsilon h$ with $\varepsilon = (2 (M + 1))^{-1}$
(where $M = \sup_\theta |h(\theta)|$) witnesses `IsNonUniqueBoolFun d f`. -/
theorem isNonUniqueBoolFun_of_signPattern {p d : ℕ}
    {h : EuclideanSpace ℝ (Fin p → Bool)} (hh : h ∈ lowFreqOrthSubspace p d)
    {f : (Fin p → Bool) → ℝ} (hf : BooleanFunction.IsBoolValued f)
    (hsign : ∀ θ, (f θ = 1 ∧ 0 < h.ofLp θ) ∨ (f θ = -1 ∧ h.ofLp θ < 0)) :
    IsNonUniqueBoolFun d f := by
  let M : ℝ := (Finset.univ : Finset (Fin p → Bool)).sup' Finset.univ_nonempty
    (fun θ ↦ |h.ofLp θ|)
  have hleM : ∀ θ : Fin p → Bool, |h.ofLp θ| ≤ M := fun θ ↦
    Finset.le_sup' (fun θ ↦ |h.ofLp θ|) (Finset.mem_univ θ)
  have hM_nonneg : 0 ≤ M :=
    (abs_nonneg (h.ofLp (fun _ ↦ false))).trans (hleM (fun _ ↦ false))
  let ε : ℝ := 1 / (2 * (M + 1))
  have hε_pos : 0 < ε := by positivity
  have hεM_lt : ε * M < 1 := by
    dsimp [ε]
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  let f' : (Fin p → Bool) → ℝ := fun θ ↦ f θ - ε * h.ofLp θ
  refine ⟨f', fun θ ↦ ?_, fun J hJ ↦ ?_⟩
  · have hεh_lt : ε * |h.ofLp θ| < 1 :=
      (mul_le_mul_of_nonneg_left (hleM θ) hε_pos.le).trans_lt hεM_lt
    rcases hf θ with hf1 | hfm1
    · have hhpos : 0 < h.ofLp θ := by
        rcases hsign θ with ⟨_, hpos⟩ | ⟨hfneg, _⟩
        · exact hpos
        · linarith
      have habs : h.ofLp θ = |h.ofLp θ| := (abs_of_pos hhpos).symm
      rw [← habs] at hεh_lt
      have hpos_prod : 0 < ε * h.ofLp θ := mul_pos hε_pos hhpos
      refine ⟨?_, ?_⟩ <;> dsimp [f'] <;> rw [hf1] <;> linarith
    · have hhneg : h.ofLp θ < 0 := by
        rcases hsign θ with ⟨hfpos, _⟩ | ⟨_, hneg⟩
        · linarith
        · exact hneg
      have habs : -h.ofLp θ = |h.ofLp θ| := (abs_of_neg hhneg).symm
      rw [← habs] at hεh_lt
      have hneg_prod : ε * h.ofLp θ < 0 := mul_neg_of_pos_of_neg hε_pos hhneg
      refine ⟨?_, ?_⟩ <;> dsimp [f'] <;> rw [hfm1] <;> linarith
  · have hh0 : BooleanFunction.fourierCoeff h.ofLp J = 0 :=
      (mem_lowFreqOrthSubspace_iff.mp hh) J hJ
    dsimp [f']
    rw [BooleanFunction.fourierCoeff_sub, BooleanFunction.fourierCoeff_smul, hh0, mul_zero,
      sub_zero]

/-- Corollary: if $h \in \mathcal{H}$ is nowhere vanishing on $\{0, 1\}^p$, then
`BooleanCube.signPattern h.ofLp` is functionally non-unique up to frequency dimension $d$. -/
theorem isNonUniqueBoolFun_signPattern_of_ne_zero {p d : ℕ}
    {h : EuclideanSpace ℝ (Fin p → Bool)} (hh : h ∈ lowFreqOrthSubspace p d)
    (hnz : ∀ θ, h.ofLp θ ≠ 0) :
    IsNonUniqueBoolFun d (signPattern h.ofLp) := by
  refine isNonUniqueBoolFun_of_signPattern hh (isBoolValued_signPattern h.ofLp) fun θ ↦ ?_
  rcases lt_or_gt_of_ne (hnz θ) with hneg | hpos
  · right
    refine ⟨?_, hneg⟩
    simp [not_lt.mpr hneg.le]
  · left
    refine ⟨?_, hpos⟩
    simp [hpos]

end SubspaceAndSignPatterns

/-! ### Hyperplane Arrangement of Projected Evaluation Vectors (Section 3.2) -/

section HyperplaneArrangementReduction

/-- Point evaluation vector $e_\theta \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,p
\to \mathrm{Bool})$ equal to $1$ at $\theta$ and $0$ elsewhere. -/
def evalVec {p : ℕ} (θ : Fin p → Bool) : EuclideanSpace ℝ (Fin p → Bool) :=
  EuclideanSpace.basisFun (Fin p → Bool) ℝ θ

/-- Definitional unfolding of `BooleanCube.evalVec`. -/
lemma evalVec_def {p : ℕ} (θ : Fin p → Bool) :
    evalVec θ = EuclideanSpace.basisFun (Fin p → Bool) ℝ θ :=
  rfl

/-- Coordinate evaluation of `BooleanCube.evalVec`. -/
@[simp, grind =]
lemma evalVec_apply {p : ℕ} (θ θ' : Fin p → Bool) :
    evalVec θ θ' = if θ' = θ then 1 else 0 := by
  classical
  rw [evalVec_def, EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply (p := 2) (𝕜 := ℝ) θ 1 θ'

/-- Inner product with `BooleanCube.evalVec θ` evaluates a vector at $\theta$. -/
@[simp, grind =]
theorem inner_evalVec_right {p : ℕ} (h : EuclideanSpace ℝ (Fin p → Bool)) (θ : Fin p → Bool) :
    ⟪h, evalVec θ⟫_ℝ = h.ofLp θ := by
  rw [evalVec_def]
  exact EuclideanSpace.inner_basisFun_real (Fin p → Bool) h θ

/-- Orthogonal projection $P_{\mathcal{H}} e_\theta \in \mathcal{H}$ of the evaluation vector
$e_\theta$ onto `BooleanCube.lowFreqOrthSubspace p d`. -/
def projEval {p d : ℕ} (θ : Fin p → Bool) : ↥(lowFreqOrthSubspace p d) :=
  ⟨(lowFreqOrthSubspace p d).starProjection (evalVec θ), Submodule.starProjection_apply_mem _ _⟩

/-- Definitional unfolding of the ambient vector underlying `BooleanCube.projEval`. -/
lemma projEval_def {p d : ℕ} (θ : Fin p → Bool) :
    (projEval (d := d) θ : EuclideanSpace ℝ (Fin p → Bool)) =
      (lowFreqOrthSubspace p d).starProjection (evalVec θ) :=
  rfl

/-- Inner product in $\mathcal{H}$ with `BooleanCube.projEval θ` evaluates $h \in \mathcal{H}$ at
$\theta$. -/
@[grind =]
theorem inner_projEval_right {p d : ℕ} (h : ↥(lowFreqOrthSubspace p d)) (θ : Fin p → Bool) :
    ⟪h, projEval (d := d) θ⟫_ℝ = h.1.ofLp θ := by
  have hsub : projEval (d := d) θ =
      (lowFreqOrthSubspace p d).orthogonalProjectionOnto (evalVec θ) :=
    rfl
  rw [hsub, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact inner_evalVec_right h.1 θ

private lemma starProjection_lowFreqSubspace_evalVec {p d : ℕ} (θ : Fin p → Bool) :
    (lowFreqSubspace p d).starProjection (evalVec θ) =
      ((2 : ℝ) ^ p)⁻¹ •
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d),
          BooleanFunction.walshChar J θ • walshVec J := by
  classical
  let s : Finset (Finset (Fin p)) := Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d)
  let v : EuclideanSpace ℝ (Fin p → Bool) :=
    ((2 : ℝ) ^ p)⁻¹ • ∑ J ∈ s, BooleanFunction.walshChar J θ • walshVec J
  have hv_mem : v ∈ lowFreqSubspace p d := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun J hJ ↦ ?_)
    exact Submodule.smul_mem _ _ (walshVec_mem_lowFreqSubspace (Finset.mem_filter.mp hJ).2)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨J', hJ', rfl⟩ := hx
    rw [inner_sub_left]
    have hlhs : ⟪evalVec θ, walshVec J'⟫_ℝ = BooleanFunction.walshChar J' θ := by
      rw [real_inner_comm, inner_evalVec_right]
      rfl
    have hrhs : ⟪v, walshVec J'⟫_ℝ = BooleanFunction.walshChar J' θ := by
      dsimp only [v]
      rw [inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
      simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_walshVec_walshVec]
      have hJ's : J' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ J', hJ'⟩
      rw [Finset.sum_eq_single J'
        (fun J _ hJJ' ↦ by simp [hJJ'])
        (fun hm ↦ absurd hJ's hm)]
      simp only [↓reduceIte]
      have hp : (2 : ℝ) ^ p ≠ 0 := by positivity
      field_simp [hp]
    rw [hlhs, hrhs, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]

/-- Explicit diagonal coordinate of the projected evaluation vector:
$(P_{\mathcal{H}} e_\theta)(\theta) = 1 - |\{J \subseteq \mathrm{Fin}\,p : |J| \le d\}| / 2^p$. -/
theorem projEval_apply_self {p d : ℕ} (θ : Fin p → Bool) :
    (projEval (d := d) θ).1.ofLp θ =
      1 - ((Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d)).card : ℝ) / (2 : ℝ) ^ p := by
  classical
  have horth : (lowFreqOrthSubspace p d).starProjection (evalVec θ) =
      evalVec θ - (lowFreqSubspace p d).starProjection (evalVec θ) := by
    rw [lowFreqOrthSubspace_def]
    exact Submodule.starProjection_orthogonal_val (evalVec θ)
  rw [projEval_def, horth, PiLp.sub_apply, starProjection_lowFreqSubspace_evalVec]
  have hev : evalVec θ θ = 1 := by simp [evalVec_apply]
  have hsum :
      (((2 : ℝ) ^ p)⁻¹ •
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d),
          BooleanFunction.walshChar J θ • walshVec J).ofLp θ =
        ((Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d)).card : ℝ) /
          (2 : ℝ) ^ p := by
    rw [PiLp.smul_apply, smul_eq_mul, sum_apply_euclideanSpace]
    simp_rw [PiLp.smul_apply, smul_eq_mul, show ∀ J : Finset (Fin p),
      (walshVec J).ofLp θ = BooleanFunction.walshChar J θ from fun _ ↦ rfl,
      BooleanFunction.walshChar_mul_self, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_eq_div]
  change (evalVec θ θ : ℝ) - _ = _
  rw [hev, hsum]

/-- Whenever $d < p$, every projected evaluation vector `projEval θ` is nonzero. -/
theorem projEval_ne_zero {p d : ℕ} (hd : d < p) (θ : Fin p → Bool) :
    projEval (d := d) θ ≠ 0 := by
  classical
  intro h0
  have hval : (projEval (d := d) θ).1.ofLp θ = 0 := by
    have := congrArg (fun v : ↥(lowFreqOrthSubspace p d) ↦ v.1.ofLp θ) h0
    simpa using this
  rw [projEval_apply_self, sub_eq_zero, eq_comm, div_eq_one_iff_eq (by positivity)] at hval
  let s : Finset (Finset (Fin p)) := Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d)
  have hssub : s ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hmem : (Finset.univ : Finset (Fin p)) ∈ s := huniv ▸ Finset.mem_univ _
    have hcard : (Finset.univ : Finset (Fin p)).card ≤ d := (Finset.mem_filter.mp hmem).2
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hcard_lt : s.card < 2 ^ p := by
    simpa [Fintype.card_finset, Fintype.card_fin] using Finset.card_lt_card hssub
  have hcard_ltR : (s.card : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hcard_lt
  exact hcard_ltR.ne hval

/-- Central hyperplane arrangement in `BooleanCube.lowFreqOrthSubspace p d` cut out by the
projected evaluation vectors `BooleanCube.projEval`. -/
def projArrangement (p d : ℕ) :
    (Fin p → Bool) → (↥(lowFreqOrthSubspace p d) →ₗ[ℝ] ℝ) × ℝ :=
  HyperplaneArrangement.centralInnerArrangement (projEval (p := p) (d := d))

/-- Definitional unfolding of `BooleanCube.projArrangement`. -/
lemma projArrangement_def (p d : ℕ) :
    projArrangement p d =
      HyperplaneArrangement.centralInnerArrangement (projEval (p := p) (d := d)) :=
  rfl

/-- Evaluation of `BooleanCube.projArrangement p d θ` at $h \in \mathcal{H}$ equals $h(\theta)$. -/
@[simp, grind =]
lemma eval_projArrangement {p d : ℕ} (θ : Fin p → Bool) (h : ↥(lowFreqOrthSubspace p d)) :
    HyperplaneArrangement.eval (projArrangement p d θ) h = h.1.ofLp θ := by
  rw [projArrangement_def, HyperplaneArrangement.eval_centralInnerArrangement, real_inner_comm,
    inner_projEval_right]

/-- Hyperplane cut out by `BooleanCube.projArrangement p d θ` inside $\mathcal{H}$. -/
lemma affineHyperplaneSet_projArrangement {p d : ℕ} (θ : Fin p → Bool) :
    HyperplaneArrangement.affineHyperplaneSet (projArrangement p d θ) =
      {h : ↥(lowFreqOrthSubspace p d) | h.1.ofLp θ = 0} := by
  rw [projArrangement_def, HyperplaneArrangement.affineHyperplaneSet_centralInnerArrangement]
  ext h
  dsimp only [Set.mem_ofPred_eq]
  rw [real_inner_comm, inner_projEval_right]

/-- For $d < p$, every hyperplane of `BooleanCube.projArrangement p d` has a nonzero linear part. -/
theorem isNonzeroAffine_projArrangement {p d : ℕ} (hd : d < p) :
    HyperplaneArrangement.IsNonzeroAffine (projArrangement p d) :=
  (HyperplaneArrangement.isNonzeroAffine_centralInnerArrangement_iff _).mpr
    (projEval_ne_zero hd)

/-- Finite type instance for $\{\pm 1\}$-valued Boolean functions on `Fin p → Bool`. -/
noncomputable instance instFintypeSubtypeBoolValuedFun (p : ℕ) :
    Fintype {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} :=
  Fintype.ofEquiv _ (subsetEquivBoolValuedFun p)

/-- Finite type instance for non-unique $\{\pm 1\}$-valued Boolean functions on `Fin p → Bool`. -/
noncomputable instance instFintypeSubtypeNonUniqueBoolFun (p d : ℕ) :
    Fintype {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} :=
  have : Finite
      {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} :=
    Finite.of_injective
      (fun f ↦ (⟨f.1, f.2.1⟩ : {g : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued g}))
      fun _ _ hEq ↦ Subtype.ext
        (congrArg (fun g : {g : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued g} ↦ g.1) hEq)
  Fintype.ofFinite _

private lemma projArrangement_nonzero_or {p d : ℕ} (hd : d < p) (θ : Fin p → Bool) :
    (projArrangement p d θ).1 ≠ 0 ∨ (projArrangement p d θ).2 ≠ 0 :=
  Or.inl ((HyperplaneArrangement.isNonzeroAffine_def _).mp
    (isNonzeroAffine_projArrangement hd) θ)

/-- Injection from full-dimensional regions of `BooleanCube.projArrangement p d` into non-unique
$\{\pm 1\}$-valued Boolean functions when $d < p$. -/
def faceOfDimToNonUniqueBoolFunEmb {p d : ℕ} (hd : d < p) :
    HyperplaneArrangement.FaceOfDim (projArrangement p d)
        (Module.finrank ℝ ↥(lowFreqOrthSubspace p d)) ↪
      {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} where
  toFun F :=
    let h := F.1.2.1.choose
    have hh_comp : ∀ θ, HyperplaneArrangement.eval (projArrangement p d θ) h ≠ 0 :=
      HyperplaneArrangement.faceOfDim_subset_complement (projArrangement p d)
        (fun θ ↦ Or.inl ((HyperplaneArrangement.isNonzeroAffine_def _).mp
          (isNonzeroAffine_projArrangement hd) θ))
        F F.1.2.1.choose_spec
    have hh_nz : ∀ θ, h.1.ofLp θ ≠ 0 := fun θ ↦ by
      simpa [eval_projArrangement] using hh_comp θ
    ⟨signPattern h.1.ofLp, isBoolValued_signPattern h.1.ofLp,
      isNonUniqueBoolFun_signPattern_of_ne_zero h.2 hh_nz⟩
  inj' F₁ F₂ hEq := by
    let h₁ := F₁.1.2.1.choose
    let h₂ := F₂.1.2.1.choose
    have h₁_nz : ∀ θ, h₁.1.ofLp θ ≠ 0 := fun θ ↦ by
      have hc := HyperplaneArrangement.faceOfDim_subset_complement (projArrangement p d)
        (projArrangement_nonzero_or hd) F₁ F₁.1.2.1.choose_spec θ
      simpa [eval_projArrangement] using hc
    have h₂_nz : ∀ θ, h₂.1.ofLp θ ≠ 0 := fun θ ↦ by
      have hc := HyperplaneArrangement.faceOfDim_subset_complement (projArrangement p d)
        (projArrangement_nonzero_or hd) F₂ F₂.1.2.1.choose_spec θ
      simpa [eval_projArrangement] using hc
    have hfun : signPattern h₁.1.ofLp = signPattern h₂.1.ofLp := congrArg Subtype.val hEq
    have hsig : HyperplaneArrangement.signVector (projArrangement p d) h₁ =
        HyperplaneArrangement.signVector (projArrangement p d) h₂ := by
      funext θ
      rw [HyperplaneArrangement.signVector_apply, HyperplaneArrangement.signVector_apply,
        eval_projArrangement, eval_projArrangement]
      have hθ := congrFun hfun θ
      simp only [signPattern_apply] at hθ
      rcases lt_or_gt_of_ne (h₁_nz θ) with h1neg | h1pos <;>
        rcases lt_or_gt_of_ne (h₂_nz θ) with h2neg | h2pos
      · rw [sign_neg h1neg, sign_neg h2neg]
      · simp [not_lt.mpr h1neg.le, h2pos] at hθ
        norm_num at hθ
      · simp [h1pos, not_lt.mpr h2neg.le] at hθ
        norm_num at hθ
      · rw [sign_pos h1pos, sign_pos h2pos]
    have hface : HyperplaneArrangement.faceAt (projArrangement p d) h₁ =
        HyperplaneArrangement.faceAt (projArrangement p d) h₂ :=
      (HyperplaneArrangement.faceAt_eq_iff (projArrangement p d) h₁ h₂).mpr hsig
    rw [HyperplaneArrangement.faceAt_eq_of_mem F₁.1.2.1.choose_spec,
      HyperplaneArrangement.faceAt_eq_of_mem F₂.1.2.1.choose_spec] at hface
    exact HyperplaneArrangement.FaceOfDim.ext hface

/-- Evaluation of `BooleanCube.faceOfDimToNonUniqueBoolFunEmb` via any representative point
$h \in F$. -/
theorem faceOfDimToNonUniqueBoolFunEmb_apply_of_mem {p d : ℕ} (hd : d < p)
    (F : HyperplaneArrangement.FaceOfDim (projArrangement p d)
      (Module.finrank ℝ ↥(lowFreqOrthSubspace p d)))
    {h : ↥(lowFreqOrthSubspace p d)} (hh : h ∈ F.1.1) :
    (faceOfDimToNonUniqueBoolFunEmb hd F).1 = signPattern h.1.ofLp := by
  ext θ
  have hsig : HyperplaneArrangement.signVector (projArrangement p d) F.1.2.1.choose =
      HyperplaneArrangement.signVector (projArrangement p d) h := by
    rw [← HyperplaneArrangement.faceAt_eq_iff,
      HyperplaneArrangement.faceAt_eq_of_mem F.1.2.1.choose_spec,
      HyperplaneArrangement.faceAt_eq_of_mem hh]
  have hθ := congrFun hsig θ
  simp only [HyperplaneArrangement.signVector_apply, eval_projArrangement] at hθ
  have hnz₁ : F.1.2.1.choose.1.ofLp θ ≠ 0 := by
    have hc := HyperplaneArrangement.faceOfDim_subset_complement (projArrangement p d)
      (projArrangement_nonzero_or hd) F F.1.2.1.choose_spec θ
    simpa [eval_projArrangement] using hc
  have hnz₂ : h.1.ofLp θ ≠ 0 := by
    have hc := HyperplaneArrangement.faceOfDim_subset_complement (projArrangement p d)
      (projArrangement_nonzero_or hd) F hh θ
    simpa [eval_projArrangement] using hc
  change signPattern F.1.2.1.choose.1.ofLp θ = signPattern h.1.ofLp θ
  simp only [signPattern_apply]
  rcases lt_or_gt_of_ne hnz₁ with h1n | h1p <;>
    rcases lt_or_gt_of_ne hnz₂ with h2n | h2p
  · simp [not_lt.mpr h1n.le, not_lt.mpr h2n.le]
  · rw [sign_neg h1n, sign_pos h2p] at hθ
    cases hθ
  · rw [sign_pos h1p, sign_neg h2n] at hθ
    cases hθ
  · simp [h1p, h2p]

/-- Injection from connected components of the complement of `BooleanCube.projArrangement p d`
into non-unique $\{\pm 1\}$-valued Boolean functions when $d < p$. -/
def connectedComponentsToNonUniqueBoolFunEmb {p d : ℕ} (hd : d < p) :
    ConnectedComponents {v : ↥(lowFreqOrthSubspace p d) |
        ∀ θ, HyperplaneArrangement.eval (projArrangement p d θ) v ≠ 0} ↪
      {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} :=
  (HyperplaneArrangement.faceOfDimEquivConnectedComponents (projArrangement p d)
    (fun θ ↦ Or.inl ((HyperplaneArrangement.isNonzeroAffine_def _).mp
      (isNonzeroAffine_projArrangement hd) θ))).symm.toEmbedding.trans
      (faceOfDimToNonUniqueBoolFunEmb hd)

/-- On a connected component `ConnectedComponents.mk v`, `connectedComponentsToNonUniqueBoolFunEmb`
evaluates to `signPattern v.1.1.ofLp`. -/
theorem connectedComponentsToNonUniqueBoolFunEmb_mk {p d : ℕ} (hd : d < p)
    (v : {v : ↥(lowFreqOrthSubspace p d) |
      ∀ θ, HyperplaneArrangement.eval (projArrangement p d θ) v ≠ 0}) :
    (connectedComponentsToNonUniqueBoolFunEmb hd (ConnectedComponents.mk v)).1 =
      signPattern v.1.1.ofLp := by
  dsimp only [connectedComponentsToNonUniqueBoolFunEmb, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply]
  refine faceOfDimToNonUniqueBoolFunEmb_apply_of_mem hd _ ?_
  change v.1 ∈ ((HyperplaneArrangement.faceOfDimEquivConnectedComponents (projArrangement p d)
    (fun θ ↦ Or.inl ((HyperplaneArrangement.isNonzeroAffine_def _).mp
      (isNonzeroAffine_projArrangement hd) θ))).symm (ConnectedComponents.mk v)).1.1
  rw [HyperplaneArrangement.faceOfDimEquivConnectedComponents_symm_apply,
    HyperplaneArrangement.coe_faceAt]
  exact HyperplaneArrangement.self_mem_faceOfPoint (projArrangement p d) v.1

/-- For $d < p$, the number of full-dimensional regions of `BooleanCube.projArrangement p d` is at
most the number of non-unique $\{\pm 1\}$-valued Boolean functions. -/
theorem card_faceOfDim_le_nonUniqueBoolFun {p d : ℕ} (hd : d < p) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (projArrangement p d)
        (Module.finrank ℝ ↥(lowFreqOrthSubspace p d))) ≤
      Fintype.card
        {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} :=
  Fintype.card_le_of_injective _ (faceOfDimToNonUniqueBoolFunEmb hd).injective

/-- For $d < p$, the number of connected components of the arrangement complement is at most the
number of non-unique $\{\pm 1\}$-valued Boolean functions. -/
theorem natCard_connectedComponents_le_nonUniqueBoolFun {p d : ℕ} (hd : d < p) :
    Nat.card (ConnectedComponents {v : ↥(lowFreqOrthSubspace p d) |
        ∀ θ, HyperplaneArrangement.eval (projArrangement p d θ) v ≠ 0}) ≤
      Fintype.card
        {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} := by
  rw [← Nat.card_eq_fintype_card (α := {f : (Fin p → Bool) → ℝ //
    BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f})]
  exact Nat.card_le_card_of_injective _ (connectedComponentsToNonUniqueBoolFunEmb hd).injective

/-- For $d < p$, the number of resilient subsets of `{projEval θ}` is at most the number of
non-unique $\{\pm 1\}$-valued Boolean functions up to frequency dimension $d$. -/
theorem card_resilient_le_nonUniqueBoolFun {p d : ℕ} (hd : d < p) :
    Fintype.card {I : Finset (Fin p → Bool) //
        HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d)) (I : Set (Fin p → Bool))} ≤
      Fintype.card
        {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f ∧ IsNonUniqueBoolFun d f} :=
  (HyperplaneArrangement.card_resilient_le_faceOfDim (projEval (p := p) (d := d))).trans
    (card_faceOfDim_le_nonUniqueBoolFun hd)

end HyperplaneArrangementReduction

/-! ### Low-Frequency Vector `wVec` and Necessary Condition for Non-Resilience (Section 3.3) -/

section ResilienceNecessary

/-- Truncated Walsh vector $w(\theta) = (w_J(\theta))_{|J| \le d}$ in
`EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d}`. -/
def wVec (p d : ℕ) (θ : Fin p → Bool) : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d} :=
  WithLp.toLp 2 (fun J ↦ BooleanFunction.walshChar J.1 θ)

/-- Definitional unfolding of `BooleanCube.wVec`. -/
lemma wVec_def (p d : ℕ) (θ : Fin p → Bool) :
    wVec p d θ = WithLp.toLp 2 (fun J ↦ BooleanFunction.walshChar J.1 θ) :=
  rfl

/-- Coordinate evaluation of `BooleanCube.wVec`. -/
@[simp, grind =]
lemma wVec_apply (p d : ℕ) (θ : Fin p → Bool) (J : {J : Finset (Fin p) // J.card ≤ d}) :
    wVec p d θ J = BooleanFunction.walshChar J.1 θ :=
  rfl

/-- Cardinality of `{J : Finset (Fin p) // J.card ≤ d}` equals
$\sum_{k=0}^{d} \binom{p}{k}$. -/
theorem card_sub_card_le_eq_sum_choose (p d : ℕ) :
    Fintype.card {J : Finset (Fin p) // J.card ≤ d} =
      ∑ k ∈ Finset.range (d + 1), p.choose k := by
  classical
  rw [Fintype.card_subtype]
  have hpart : Finset.univ.filter (fun J : Finset (Fin p) ↦ J.card ≤ d) =
      (Finset.range (d + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset (Fin p)).powersetCard k) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hJ
      exact ⟨J.card, Nat.lt_succ_of_le hJ, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.lt_succ_iff.mp hk
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro J hJ₁ hJ₂
    exact hne ((Finset.mem_powersetCard.mp hJ₁).2.symm.trans (Finset.mem_powersetCard.mp hJ₂).2)

/-- Squared Euclidean norm of `BooleanCube.wVec p d θ` equals $\binom{p}{\le d}$. -/
theorem norm_wVec_sq (p d : ℕ) (θ : Fin p → Bool) :
    ‖wVec p d θ‖ ^ 2 = (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [wVec_apply, BooleanFunction.walshChar_sq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- Euclidean norm of `BooleanCube.wVec p d θ` equals $\sqrt{\binom{p}{\le d}}$. -/
theorem norm_wVec (p d : ℕ) (θ : Fin p → Bool) :
    ‖wVec p d θ‖ = Real.sqrt (Fintype.card {J : Finset (Fin p) // J.card ≤ d} : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_wVec_sq]

/-- **Strengthened necessary condition for non-resilience**: for all $p, d \in \mathbb{N}$ and
$\Theta \subseteq \{0, 1\}^p$, if $\Theta^c$ is not resilient for `{projEval θ}`, then there
exist $\theta_0 \in \Theta$ and $b \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\{J : |J| \le d\}$
with $\langle w(\theta_0), b \rangle = 1$, $b \ne 0$, and $\langle w(\theta), b \rangle = 0$ for
all $\theta \in \Theta \setminus \{\theta_0\}$. -/
theorem resilience_necessary {p d : ℕ} (Θ : Finset (Fin p → Bool))
    (hnot : ¬ HyperplaneArrangement.IsResilient ℝ (projEval (p := p) (d := d))
      ((Θᶜ : Finset (Fin p → Bool)) : Set (Fin p → Bool))) :
    ∃ θ₀ ∈ Θ, ∃ b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d},
      ⟪wVec p d θ₀, b⟫_ℝ = 1 ∧ b ≠ 0 ∧ ∀ θ ∈ Θ, θ ≠ θ₀ → ⟪wVec p d θ, b⟫_ℝ = 0 := by
  classical
  rw [HyperplaneArrangement.isResilient_iff] at hnot
  push Not at hnot
  obtain ⟨θ₀, hθ₀_not, hθ₀_span⟩ := hnot
  have hθ₀ : θ₀ ∈ Θ := by simpa using hθ₀_not
  have hspan_comb : ∃ a : (Fin p → Bool) → ℝ,
      projEval (p := p) (d := d) θ₀ = ∑ θ ∈ Θᶜ, a θ • projEval (p := p) (d := d) θ := by
    let S : Submodule ℝ ↥(lowFreqOrthSubspace p d) :=
      { carrier := {v | ∃ a : (Fin p → Bool) → ℝ, v = ∑ θ ∈ Θᶜ, a θ • projEval (p := p) (d := d) θ}
        add_mem' := by
          rintro x y ⟨ax, rfl⟩ ⟨ay, rfl⟩
          exact ⟨fun θ ↦ ax θ + ay θ, by
            simp_rw [add_smul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro r x ⟨ax, rfl⟩
          exact ⟨fun θ ↦ r * ax θ, by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun θ _ ↦ ?_
            rw [smul_smul]⟩ }
    have hle : Submodule.span ℝ (projEval (p := p) (d := d) ''
        ((Θᶜ : Finset (Fin p → Bool)) : Set (Fin p → Bool))) ≤ S := by
      rw [Submodule.span_le]
      rintro v ⟨θ, hθ, rfl⟩
      refine ⟨fun θ' ↦ if θ' = θ then 1 else 0, ?_⟩
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_coe.mp hθ, ↓reduceIte]
    exact hle hθ₀_span
  obtain ⟨a, ha⟩ := hspan_comb
  have ha_val : (projEval (p := p) (d := d) θ₀).1 =
      ∑ θ ∈ Θᶜ, a θ • (projEval (p := p) (d := d) θ).1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val ha
  have hdiff_mem : evalVec θ₀ - ∑ θ ∈ Θᶜ, a θ • evalVec θ ∈ lowFreqSubspace p d := by
    rw [← orthogonal_lowFreqOrthSubspace_eq p d]
    have hpt : ∀ θ : Fin p → Bool,
        evalVec θ - (projEval (p := p) (d := d) θ).1 ∈ (lowFreqOrthSubspace p d)ᗮ := fun θ ↦ by
      rw [projEval_def]
      exact Submodule.sub_starProjection_mem_orthogonal (evalVec θ)
    have heq : evalVec θ₀ - ∑ θ ∈ Θᶜ, a θ • evalVec θ =
        (evalVec θ₀ - (projEval (p := p) (d := d) θ₀).1) -
          ∑ θ ∈ Θᶜ, a θ • (evalVec θ - (projEval (p := p) (d := d) θ).1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← ha_val]
      abel
    rw [heq]
    exact Submodule.sub_mem _ (hpt θ₀)
      (Submodule.sum_mem _ fun θ _ ↦ Submodule.smul_mem _ _ (hpt θ))
  have hlow_comb : ∃ b₀ : {J : Finset (Fin p) // J.card ≤ d} → ℝ,
      evalVec θ₀ - ∑ θ ∈ Θᶜ, a θ • evalVec θ =
        ∑ J : {J : Finset (Fin p) // J.card ≤ d}, b₀ J • walshVec J.1 := by
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin p → Bool)) :=
      { carrier := {v | ∃ b₀ : {J : Finset (Fin p) // J.card ≤ d} → ℝ,
          v = ∑ J : {J : Finset (Fin p) // J.card ≤ d}, b₀ J • walshVec J.1}
        add_mem' := by
          rintro x y ⟨bx, rfl⟩ ⟨by_, rfl⟩
          exact ⟨fun J ↦ bx J + by_ J, by simp_rw [add_smul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro r x ⟨bx, rfl⟩
          exact ⟨fun J ↦ r * bx J, by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            rw [smul_smul]⟩ }
    have hle : lowFreqSubspace p d ≤ T := by
      rw [lowFreqSubspace_def, Submodule.span_le]
      rintro v ⟨J, hJ, rfl⟩
      refine ⟨fun K ↦ if K = ⟨J, hJ⟩ then 1 else 0, ?_⟩
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hle hdiff_mem
  obtain ⟨b₀, hb₀⟩ := hlow_comb
  let b : EuclideanSpace ℝ {J : Finset (Fin p) // J.card ≤ d} := WithLp.toLp 2 b₀
  have hinner_eval : ∀ θ : Fin p → Bool,
      ⟪wVec p d θ, b⟫_ℝ = (evalVec θ₀).ofLp θ - ∑ θ' ∈ Θᶜ, a θ' * (evalVec θ').ofLp θ := fun θ ↦ by
    have hsum_w : ⟪wVec p d θ, b⟫_ℝ =
        (∑ J : {J : Finset (Fin p) // J.card ≤ d}, b₀ J • walshVec J.1).ofLp θ := by
      rw [PiLp.inner_apply, sum_apply_euclideanSpace]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, wVec_apply, PiLp.smul_apply, smul_eq_mul]
      change b₀ J * BooleanFunction.walshChar J.1 θ = b₀ J * (walshVec J.1).ofLp θ
      rfl
    rw [hsum_w, ← hb₀, PiLp.sub_apply, sum_apply_euclideanSpace]
    simp_rw [PiLp.smul_apply, smul_eq_mul]
  have h1 : ⟪wVec p d θ₀, b⟫_ℝ = 1 := by
    rw [hinner_eval θ₀]
    have h0 : (evalVec θ₀).ofLp θ₀ = 1 := by simp [evalVec_apply]
    have hsum0 : ∑ θ' ∈ Θᶜ, a θ' * (evalVec θ').ofLp θ₀ = 0 :=
      Finset.sum_eq_zero fun θ' hθ' ↦ by
        have hne : θ₀ ≠ θ' := fun hEq ↦ hθ₀_not (by simpa [hEq] using hθ')
        change a θ' * evalVec θ' θ₀ = 0
        simp [evalVec_apply, hne]
    rw [h0, hsum0, sub_zero]
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, inner_zero_right] at h1
    norm_num at h1
  refine ⟨θ₀, hθ₀, b, h1, hb_ne, fun θ hθ hne ↦ ?_⟩
  rw [hinner_eval θ]
  have h0 : (evalVec θ₀).ofLp θ = 0 := by simp [evalVec_apply, hne]
  have hsum0 : ∑ θ' ∈ Θᶜ, a θ' * (evalVec θ').ofLp θ = 0 :=
    Finset.sum_eq_zero fun θ' hθ' ↦ by
      have hne' : θ ≠ θ' := fun hEq ↦ by
        rw [hEq] at hθ
        exact (Finset.mem_compl.mp hθ') hθ
      change a θ' * evalVec θ' θ = 0
      simp [evalVec_apply, hne']
  rw [h0, hsum0, sub_zero]

end ResilienceNecessary

/-! ### Concrete Witness on `p = 3, d = 1` -/

section Witness

private lemma mem_lowFreqOrthSubspace_three_one_iff (h : EuclideanSpace ℝ (Fin 3 → Bool)) :
    h ∈ lowFreqOrthSubspace 3 1 ↔
      ∀ J : Finset (Fin 3), J.card ≤ 1 → BooleanFunction.fourierCoeff h.ofLp J = 0 :=
  mem_lowFreqOrthSubspace_iff

/-- Concrete witness on $p = 3, d = 1$: every `projEval θ` is nonzero, a $3$-element subset of
`Fin 3 → Bool` is resilient for `{projEval θ}` in the $4$-dimensional subspace $\mathcal{H}$,
and `walshVec {0, 1} ∈ lowFreqOrthSubspace 3 1` produces a non-unique Boolean function
`IsNonUniqueBoolFun 1`. -/
theorem signPatterns_witness_p3_d1 :
    let θ₀ : Fin 3 → Bool := ![false, false, false]
    let θ₁ : Fin 3 → Bool := ![true, true, false]
    let θ₂ : Fin 3 → Bool := ![true, false, true]
    let I : Finset (Fin 3 → Bool) := {θ₀, θ₁, θ₂}
    let h : EuclideanSpace ℝ (Fin 3 → Bool) := walshVec ({0, 1} : Finset (Fin 3))
    (∀ θ : Fin 3 → Bool, projEval (p := 3) (d := 1) θ ≠ 0) ∧
    I.card = 3 ∧
    HyperplaneArrangement.IsResilient ℝ (projEval (p := 3) (d := 1)) (I : Set (Fin 3 → Bool)) ∧
    h ∈ lowFreqOrthSubspace 3 1 ∧
    IsNonUniqueBoolFun 1 (signPattern h.ofLp) := by
  intro θ₀ θ₁ θ₂ I h
  have hproj_ne : ∀ θ : Fin 3 → Bool, projEval (p := 3) (d := 1) θ ≠ 0 :=
    projEval_ne_zero (by omega : 1 < 3)
  have h01 : θ₀ ≠ θ₁ := fun heq ↦ by simpa [θ₀, θ₁] using congrFun heq 0
  have h02 : θ₀ ≠ θ₂ := fun heq ↦ by simpa [θ₀, θ₂] using congrFun heq 0
  have h12 : θ₁ ≠ θ₂ := fun heq ↦ by simpa [θ₁, θ₂] using congrFun heq 1
  have hI_card : I.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_pair h12]
  have hres : HyperplaneArrangement.IsResilient ℝ (projEval (p := 3) (d := 1))
      (I : Set (Fin 3 → Bool)) := by
    let g_amb : EuclideanSpace ℝ (Fin 3 → Bool) :=
      -walshVec ({0, 1} : Finset (Fin 3)) - walshVec ({0, 2} : Finset (Fin 3)) +
        walshVec ({1, 2} : Finset (Fin 3)) + walshVec ({0, 1, 2} : Finset (Fin 3))
    have hg_mem : g_amb ∈ lowFreqOrthSubspace 3 1 := by
      rw [mem_lowFreqOrthSubspace_three_one_iff]
      intro J hJ
      have hne01 : ({0, 1} : Finset (Fin 3)) ≠ J := fun heq ↦ by
        have := congrArg Finset.card heq; simp at this; omega
      have hne02 : ({0, 2} : Finset (Fin 3)) ≠ J := fun heq ↦ by
        have := congrArg Finset.card heq; simp at this; omega
      have hne12 : ({1, 2} : Finset (Fin 3)) ≠ J := fun heq ↦ by
        have := congrArg Finset.card heq; simp at this; omega
      have hne012 : ({0, 1, 2} : Finset (Fin 3)) ≠ J := fun heq ↦ by
        have := congrArg Finset.card heq; simp at this; omega
      have hg_ofLp : g_amb.ofLp = fun θ ↦
          ((-BooleanFunction.walshChar {0, 1} θ - BooleanFunction.walshChar {0, 2} θ) +
            BooleanFunction.walshChar {1, 2} θ) + BooleanFunction.walshChar {0, 1, 2} θ :=
        rfl
      rw [hg_ofLp, BooleanFunction.fourierCoeff_add, BooleanFunction.fourierCoeff_add,
        BooleanFunction.fourierCoeff_sub, BooleanFunction.fourierCoeff_neg,
        BooleanFunction.fourierCoeff_walshChar, BooleanFunction.fourierCoeff_walshChar,
        BooleanFunction.fourierCoeff_walshChar, BooleanFunction.fourierCoeff_walshChar]
      simp [hne01, hne02, hne12, hne012]
    let g : ↥(lowFreqOrthSubspace 3 1) := ⟨g_amb, hg_mem⟩
    have hg_val : ∀ θ : Fin 3 → Bool,
        g.1.ofLp θ =
          -CommunicationComplexity.boolSign (θ 0) * CommunicationComplexity.boolSign (θ 1) -
          CommunicationComplexity.boolSign (θ 0) * CommunicationComplexity.boolSign (θ 2) +
          CommunicationComplexity.boolSign (θ 1) * CommunicationComplexity.boolSign (θ 2) +
          CommunicationComplexity.boolSign (θ 0) * CommunicationComplexity.boolSign (θ 1) *
            CommunicationComplexity.boolSign (θ 2) := fun θ ↦ by
      change (-BooleanFunction.walshChar {0, 1} θ - BooleanFunction.walshChar {0, 2} θ) +
        BooleanFunction.walshChar {1, 2} θ + BooleanFunction.walshChar {0, 1, 2} θ = _
      simp only [BooleanFunction.walshChar_def]
      rw [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
        Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
        Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
        Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
        Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
      ring
    have hg_zero : ∀ θ ∈ I, ⟪g, projEval (p := 3) (d := 1) θ⟫_ℝ = 0 := by
      intro θ hθ
      rw [inner_projEval_right, hg_val]
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl | rfl <;>
        norm_num [θ₀, θ₁, θ₂, CommunicationComplexity.boolSign_false,
          CommunicationComplexity.boolSign_true]
    have hg_orth : g ∈
        (Submodule.span ℝ (projEval (p := 3) (d := 1) '' (I : Set (Fin 3 → Bool))))ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨θ, hθ, rfl⟩ := hx
        exact hg_zero θ hθ
      | zero => exact inner_zero_right g
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul r x _ hx => rw [inner_smul_right, hx, mul_zero]
    rw [HyperplaneArrangement.isResilient_iff]
    intro θ hθ hspan
    have hzero : ⟪g, projEval (p := 3) (d := 1) θ⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hg_orth _ hspan
    rw [inner_projEval_right, hg_val] at hzero
    have hθ_ne : θ ≠ θ₀ ∧ θ ≠ θ₁ ∧ θ ≠ θ₂ := by
      simp only [I, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hθ
      exact hθ
    have h_eq : ∀ θ' : Fin 3 → Bool,
        θ 0 = θ' 0 → θ 1 = θ' 1 → θ 2 = θ' 2 → θ = θ' := fun θ' h0 h1 h2 ↦
      funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
    rcases hb0 : θ 0 <;> rcases hb1 : θ 1 <;> rcases hb2 : θ 2
    all_goals
      first
      | exact absurd (h_eq θ₀ hb0 hb1 hb2) hθ_ne.1
      | exact absurd (h_eq θ₁ hb0 hb1 hb2) hθ_ne.2.1
      | exact absurd (h_eq θ₂ hb0 hb1 hb2) hθ_ne.2.2
      | norm_num [hb0, hb1, hb2, CommunicationComplexity.boolSign_false,
          CommunicationComplexity.boolSign_true] at hzero
  have hh_mem : h ∈ lowFreqOrthSubspace 3 1 := by
    rw [mem_lowFreqOrthSubspace_three_one_iff]
    intro J hJ
    have hne : ({0, 1} : Finset (Fin 3)) ≠ J := fun heq ↦ by
      have := congrArg Finset.card heq; simp at this; omega
    have h_ofLp : h.ofLp = BooleanFunction.walshChar {0, 1} := rfl
    rw [h_ofLp, BooleanFunction.fourierCoeff_walshChar]
    simp [hne]
  have hh_nz : ∀ θ : Fin 3 → Bool, h.ofLp θ ≠ 0 := fun θ ↦ by
    have hsq : h.ofLp θ ^ 2 = 1 := BooleanFunction.walshChar_sq {0, 1} θ
    intro h0
    rw [h0] at hsq
    norm_num at hsq
  exact ⟨hproj_ne, hI_card, hres, hh_mem, isNonUniqueBoolFun_signPattern_of_ne_zero hh_mem hh_nz⟩

end Witness

end BooleanCube

end
