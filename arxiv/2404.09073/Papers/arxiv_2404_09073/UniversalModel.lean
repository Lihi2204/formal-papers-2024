module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09073.Defs

/-!
# Universal Operator Models for Admissible Noncommutative Domains

Properties of the weighted left creation tuple $\mathbf{W} = (W_1, \dots, W_n)$ associated with
an admissible free holomorphic function $g$, its tensor-product lift $\mathbf{W} \otimes I_E$,
isometric intertwiners and compressions to jointly co-invariant subspaces, and the universal model
characterization of pure $n$-tuples via the noncommutative Berezin kernel $K_{g,T}$, from
Gelu Popescu, *Noncommutative domains, universal operator models, and operator algebras, II*
(`arXiv:2404.09073`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder

universe u v

/-! ### Strong-Operator, Weak-Operator, and Projection Helpers -/

private theorem tendsto_apply_of_dense_span_of_norm_le {X Y ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {l : Filter ι} {A : ι → (X →L[ℂ] Y)} {B : X →L[ℂ] Y} {S : Set X} {C : ℝ}
    (hS : Dense (Submodule.span ℂ S : Set X)) (hC : ∀ i, ‖A i‖ ≤ C)
    (hlim : ∀ s ∈ S, Tendsto (fun i ↦ A i s) l (𝓝 (B s))) (x : X) :
    Tendsto (fun i ↦ A i x) l (𝓝 (B x)) := by
  have hspan : ∀ u ∈ Submodule.span ℂ S, Tendsto (fun i ↦ A i u) l (𝓝 (B u)) := fun u hu ↦ by
    refine Submodule.span_induction (fun s hs ↦ hlim s hs) ?_ ?_ ?_ hu
    · simp only [map_zero]; exact tendsto_const_nhds
    · intro a b _ _ ha hb; simp only [map_add]; exact ha.add hb
    · intro c a _ ha; simp only [map_smul]; exact ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max C 0 + ‖B‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨u, hxu, hu⟩ := Metric.dense_iff.mp hS x (ε / (2 * M)) (by positivity)
  have hdist : ‖x - u‖ < ε / (2 * M) := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact Metric.mem_ball.mp hxu
  filter_upwards [Metric.tendsto_nhds.mp (hspan u hu) (ε / 2) (by positivity)] with i hi
  rw [dist_eq_norm] at hi ⊢
  have hsplit : A i x - B x = A i (x - u) + (A i u - B u) + B (u - x) := by
    rw [map_sub, map_sub]; abel
  have htri : ‖A i x - B x‖ ≤ ‖A i (x - u)‖ + ‖A i u - B u‖ + ‖B (u - x)‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 : ‖A i (x - u)‖ ≤ max C 0 * ‖x - u‖ :=
    ((A i).le_opNorm (x - u)).trans
      (mul_le_mul_of_nonneg_right ((hC i).trans (le_max_left C 0)) (norm_nonneg _))
  have h2 : ‖B (u - x)‖ ≤ ‖B‖ * ‖x - u‖ := by
    rw [norm_sub_rev x u]; exact B.le_opNorm (u - x)
  have h3 : (max C 0 + ‖B‖) * ‖x - u‖ < ε / 2 := by
    have hlt : M * ‖x - u‖ < ε / 2 := by
      have hmul := mul_lt_mul_of_pos_left hdist hM
      rwa [show M * (ε / (2 * M)) = ε / 2 by field_simp] at hmul
    exact (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)).trans_lt hlt
  linarith

private theorem ofCLM_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H)) :
    ContinuousLinearMapWOT.ofCLM (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousLinearMapWOT.ofCLM (f i) :=
  map_sum ContinuousLinearMapWOT.addEquiv.symm f s

private theorem hasSum_wot_of_hasSum_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} {f : ι → (H →L[ℂ] H)} {B : H →L[ℂ] H}
    (h : ∀ x : H, HasSum (fun i ↦ f i x) (B x)) :
    HasSum (fun i ↦ ContinuousLinearMapWOT.ofCLM (f i)) (ContinuousLinearMapWOT.ofCLM B) := by
  refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun x y ↦ ?_).congr
    fun s ↦ ofCLM_sum s f
  exact ((innerSL ℂ y).continuous.continuousAt.tendsto.comp (h x)).congr fun s ↦ by
    simp [sum_apply]

private theorem isStarProjection_finset_sum_rankOne_fockBasisVec (n : ℕ)
    (s : Finset (FreeMonoid (Fin n))) :
    IsStarProjection
      (∑ α ∈ s, InnerProductSpace.rankOne ℂ (fockBasisVec n α) (fockBasisVec n α)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert α t hα ih =>
    rw [Finset.sum_insert hα]
    refine (InnerProductSpace.isStarProjection_rankOne_self (norm_fockBasisVec n α)).add ih ?_
    ext1 x
    simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply, inner_sum,
      inner_smul_right, zero_apply]
    have hzero :
        ∑ β ∈ t, ⟪fockBasisVec n β, x⟫_ℂ * ⟪fockBasisVec n α, fockBasisVec n β⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ by
        have hne : α ≠ β := fun h ↦ hα (h ▸ hβ)
        rw [inner_fockBasisVec, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    rw [hzero, zero_smul]

private theorem ext_inner_fockBasisVec_tmul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {u v : HilbertTensor ℂ (FullFockSpace n) E}
    (h : ∀ (α : FreeMonoid (Fin n)) (d : E),
      ⟪HilbertTensor.tmul ℂ (fockBasisVec n α) d, u⟫_ℂ =
        ⟪HilbertTensor.tmul ℂ (fockBasisVec n α) d, v⟫_ℂ) :
    u = v := by
  refine HilbertTensor.ext_inner_tmul_right fun x d ↦ ?_
  let fu : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ u).comp (HilbertTensor.tmulLeft ℂ d)
  let fv : FullFockSpace n →L[ℂ] ℂ := (innerSL ℂ v).comp (HilbertTensor.tmulLeft ℂ d)
  have hEq : fu x = fv x := by
    have hfu := fu.hasSum ((fockHilbertBasis n).hasSum_repr x)
    have hfv := fv.hasSum ((fockHilbertBasis n).hasSum_repr x)
    refine hfu.unique (hfv.congr_fun fun α ↦ ?_)
    simp only [fu, fv, map_smul, ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply,
      innerSL_apply_apply, fockHilbertBasis_apply]
    congr 1; rw [← inner_conj_symm u, ← inner_conj_symm v, h α d]
  simpa only [fu, fv, ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply,
    innerSL_apply_apply] using hEq

private theorem isPositive_adjoint_conj {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Δ : K →L[ℂ] K} (hΔ : 0 ≤ Δ) (V : H →L[ℂ] K) :
    0 ≤ V† ∘L Δ ∘L V := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hΔ ⊢
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hΔ.isSelfAdjoint,
      ContinuousLinearMap.comp_assoc]
  · change 0 ≤ RCLike.re ⟪(V† ∘L Δ ∘L V) x, x⟫_ℂ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    exact hΔ.re_inner_nonneg_left (V x)

/-! ### Universal Model $\mathbf{W}$ on Full Fock Space -/

section WeightedLeftCreationModel

variable {n : ℕ}

/-- Constant term normalization $b_1 = 1$ for a positive bounded weight sequence. -/
theorem HasPositiveBoundedWeights.one {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) : b 1 = 1 :=
  ((hasPositiveBoundedWeights_iff b).mp hb).1

/-- Strict positivity $b_\alpha > 0$ for every word $\alpha$. -/
theorem HasPositiveBoundedWeights.pos {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) (α : FreeMonoid (Fin n)) : 0 < b α :=
  ((hasPositiveBoundedWeights_iff b).mp hb).2.1 α

/-- Nonnegativity $0 \le b_\alpha$ for every word $\alpha$. -/
theorem HasPositiveBoundedWeights.nonneg {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) (α : FreeMonoid (Fin n)) : 0 ≤ b α :=
  (hb.pos α).le

/-- An admissible coefficient sequence has positive bounded step ratios. -/
theorem IsAdmissible.hasPositiveBoundedWeights {b : FreeMonoid (Fin n) → ℝ}
    (hadm : IsAdmissible b) : HasPositiveBoundedWeights b :=
  ((isAdmissible_iff b).mp hadm).choose

/-- An admissible coefficient sequence has uniformly norm-bounded defect partial sums on the
weighted left creation tuple. -/
theorem IsAdmissible.bddAbove_defectPartialSum {b : FreeMonoid (Fin n) → ℝ}
    (hb : HasPositiveBoundedWeights b) (hadm : IsAdmissible b) :
    BddAbove (Set.range fun k : ℕ ↦
      ‖defectPartialSum (formalInv b) (weightedLeftCreation b hb) k‖) :=
  ((isAdmissible_iff b).mp hadm).choose_spec.2

variable (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

/-- For $k \ge |\gamma|$, the $k$-th defect partial sum of $\mathbf{W}$ acts on $e_\gamma$ as
the vacuum projection $P_{\mathbb{C} e_1}$. -/
theorem defectPartialSum_weightedLeftCreation_apply_basis_of_le {γ : FreeMonoid (Fin n)} {k : ℕ}
    (hk : γ.toList.length ≤ k) :
    defectPartialSum (formalInv b) (weightedLeftCreation b hb) k (fockBasisVec n γ) =
      vacProj n (fockBasisVec n γ) := by
  rw [defectPartialSum_weightedLeftCreation_apply_basis,
    Nat.min_eq_right (Nat.add_le_add_right hk 1), ← seriesMul_def,
    seriesMul_formalInv_left hb.one, vacProj_apply_fockBasisVec]
  split_ifs with h
  · subst h; simp [hb.one, fockVac_def]
  · simp

/-- Strong-operator convergence of the defect partial sums of the weighted left creation tuple
$\mathbf{W}$ to the vacuum projection $P_{\mathbb{C} e_1}$. -/
theorem tendsto_defectPartialSum_weightedLeftCreation_apply (hadm : IsAdmissible b)
    (x : FullFockSpace n) :
    Tendsto (fun k ↦ defectPartialSum (formalInv b) (weightedLeftCreation b hb) k x)
      atTop (𝓝 (vacProj n x)) := by
  obtain ⟨C, hC⟩ := hadm.bddAbove_defectPartialSum hb
  have hdense : Dense (Submodule.span ℂ (Set.range (fockBasisVec n)) : Set (FullFockSpace n)) := by
    have hrange : Set.range (fockHilbertBasis n) = Set.range (fockBasisVec n) := by ext y; simp
    rw [← hrange]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (fockHilbertBasis n).dense_span
  refine tendsto_apply_of_dense_span_of_norm_le hdense (fun k ↦ hC ⟨k, rfl⟩) ?_ x
  rintro _ ⟨γ, rfl⟩
  exact tendsto_atTop_of_eventually_const (i₀ := γ.toList.length) fun k hk ↦
    defectPartialSum_weightedLeftCreation_apply_basis_of_le b hb hk

/-- The defect operator of the weighted left creation tuple $\mathbf{W}$ is the vacuum
projection $P_{\mathbb{C} e_1}$. -/
theorem hasDefectOp_weightedLeftCreation (hadm : IsAdmissible b) :
    HasDefectOp b (weightedLeftCreation b hb) (vacProj n) :=
  (hasDefectOp_iff_inner b (weightedLeftCreation b hb) (vacProj n)).mpr fun x y ↦
    (innerSL ℂ x).continuous.continuousAt.tendsto.comp
      (tendsto_defectPartialSum_weightedLeftCreation_apply b hb hadm y)

/-- Explicit value $\Delta_{g^{-1}}(\mathbf{W}, \mathbf{W}^*) = P_{\mathbb{C} e_1}$. -/
theorem defectOp_weightedLeftCreation (hadm : IsAdmissible b) :
    defectOp b (weightedLeftCreation b hb) = vacProj n :=
  defectOp_eq_of_hasDefectOp (hasDefectOp_weightedLeftCreation b hb hadm)

/-- Each Berezin summand $b_\alpha W_\alpha P_{\mathbb{C} e_1} W_\alpha^*$ is the rank-one
orthogonal projection onto $\mathbb{C} e_\alpha$. -/
theorem berezinTerm_weightedLeftCreation_eq_rankOne (α : FreeMonoid (Fin n)) :
    (b α : ℂ) • (wordOp (weightedLeftCreation b hb) α * vacProj n *
        (wordOp (weightedLeftCreation b hb) α)†) =
      InnerProductSpace.rankOne ℂ (fockBasisVec n α) (fockBasisVec n α) := by
  ext1 x
  rw [smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, vacProj_apply, map_smul,
    wordOp_weightedLeftCreation_apply_vac, InnerProductSpace.rankOne_apply,
    ← inner_fockBasisVec_left, ← fockVac_def, ContinuousLinearMap.adjoint_inner_right,
    wordOp_weightedLeftCreation_apply_vac, inner_smul_left, Complex.conj_ofReal, smul_smul,
    smul_smul]
  congr 1
  have hpos : 0 < b α := hb.pos α
  have hmul : (b α : ℂ) * (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ) =
      1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  calc (b α : ℂ) * ((((Real.sqrt (b α))⁻¹ : ℝ) : ℂ) * ⟪fockBasisVec n α, x⟫_ℂ) *
        (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ)
      = ((b α : ℂ) * (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ)) *
          ⟪fockBasisVec n α, x⟫_ℂ := by ring
    _ = ⟪fockBasisVec n α, x⟫_ℂ := by rw [hmul, one_mul]

/-- Evaluation of the $\alpha$-th Berezin summand of $\mathbf{W}$ at $x \in F^2(H_n)$. -/
theorem berezinTerm_weightedLeftCreation_apply (α : FreeMonoid (Fin n)) (x : FullFockSpace n) :
    ((b α : ℂ) • (wordOp (weightedLeftCreation b hb) α * vacProj n *
        (wordOp (weightedLeftCreation b hb) α)†)) x =
      x α • fockBasisVec n α := by
  rw [berezinTerm_weightedLeftCreation_eq_rankOne, InnerProductSpace.rankOne_apply,
    inner_fockBasisVec_left]

/-- Strong-operator resolution of the identity $\sum_\alpha b_\alpha W_\alpha P_{\mathbb{C} e_1}
W_\alpha^* = I$ for the weighted left creation tuple $\mathbf{W}$. -/
theorem hasSum_berezin_weightedLeftCreation_apply (x : FullFockSpace n) :
    HasSum (fun α ↦ ((b α : ℂ) • (wordOp (weightedLeftCreation b hb) α * vacProj n *
        (wordOp (weightedLeftCreation b hb) α)†)) x) x := by
  have hs := (fockHilbertBasis n).hasSum_repr x
  simp only [fockHilbertBasis_repr, LinearIsometryEquiv.coe_refl, id_eq,
    fockHilbertBasis_apply] at hs
  exact hs.congr_fun fun α ↦ berezinTerm_weightedLeftCreation_apply b hb α x

/-- The weighted left creation tuple $\mathbf{W}$ lies in $\mathcal{D}_{g^{-1}}(F^2(H_n))$. -/
theorem inNoncommDomain_weightedLeftCreation (hadm : IsAdmissible b) :
    InNoncommDomain b (weightedLeftCreation b hb) :=
  (inNoncommDomain_iff b (weightedLeftCreation b hb)).mpr
    ⟨vacProj n, hasDefectOp_weightedLeftCreation b hb hadm, (vacProj_isStarProjection n).nonneg,
      1, le_rfl, hasSum_wot_of_hasSum_apply (hasSum_berezin_weightedLeftCreation_apply b hb)⟩

/-- The weighted left creation tuple $\mathbf{W}$ is a pure tuple in
$\mathcal{D}_{g^{-1}}(F^2(H_n))$. -/
theorem isPureTuple_weightedLeftCreation (hadm : IsAdmissible b) :
    IsPureTuple b (weightedLeftCreation b hb) := by
  refine (isPureTuple_iff b (weightedLeftCreation b hb)).mpr
    ⟨inNoncommDomain_weightedLeftCreation b hb hadm, ?_⟩
  rw [defectOp_weightedLeftCreation b hb hadm]
  exact hasSum_wot_of_hasSum_apply (hasSum_berezin_weightedLeftCreation_apply b hb)

end WeightedLeftCreationModel

/-! ### Tensor-Product Lift $\mathbf{W} \otimes I_E$ -/

section TensorModel

variable {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
variable (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The amplified universal model tuple $W_i \mathbin{\widehat{\otimes}} I_E$ on
$F^2(H_n) \mathbin{\widehat{\otimes}} E$. -/
noncomputable abbrev tensorModel :
    Fin n → (HilbertTensor ℂ (FullFockSpace n) E →L[ℂ]
      HilbertTensor ℂ (FullFockSpace n) E) :=
  fun i ↦ HilbertTensor.mapL (weightedLeftCreation b hb i) (.id ℂ E)

private theorem tensorModel_eq_includeLeft :
    tensorModel b hb E = fun i ↦
      HilbertTensor.includeLeftStarAlgHom ℂ (FullFockSpace n) E (weightedLeftCreation b hb i) :=
  funext fun i ↦ (HilbertTensor.includeLeftStarAlgHom_apply (weightedLeftCreation b hb i)).symm

/-- Defect partial sums commute with tensoring on the right by $I_E$. -/
theorem defectPartialSum_tensorModel (a : FreeMonoid (Fin n) → ℝ) (k : ℕ) :
    defectPartialSum a (tensorModel b hb E) k =
      HilbertTensor.mapL (defectPartialSum a (weightedLeftCreation b hb) k) (.id ℂ E) := by
  rw [tensorModel_eq_includeLeft, ← HilbertTensor.includeLeftStarAlgHom_apply,
    defectPartialSum_def, defectPartialSum_def, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, map_mul, ← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, map_star, wordOp_starAlgHom]

/-- Strong-operator convergence of the defect partial sums of $\mathbf{W} \otimes I_E$ to
$P_{\mathbb{C} e_1} \otimes I_E$. -/
theorem tendsto_defectPartialSum_tensorModel_apply (hadm : IsAdmissible b)
    (ξ : HilbertTensor ℂ (FullFockSpace n) E) :
    Tendsto (fun k ↦ defectPartialSum (formalInv b) (tensorModel b hb E) k ξ)
      atTop (𝓝 (HilbertTensor.mapL (vacProj n) (.id ℂ E) ξ)) := by
  obtain ⟨C, hC⟩ := hadm.bddAbove_defectPartialSum hb
  refine tendsto_apply_of_dense_span_of_norm_le HilbertTensor.dense_span_tmul (C := C)
    (fun k ↦ ?_) ?_ ξ
  · rw [defectPartialSum_tensorModel]
    exact (HilbertTensor.norm_mapL_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (hC ⟨k, rfl⟩))
  · rintro _ ⟨x, e, rfl⟩
    have ht := (HilbertTensor.tmulLeft ℂ e).continuous.continuousAt.tendsto.comp
      (tendsto_defectPartialSum_weightedLeftCreation_apply b hb hadm x)
    rw [HilbertTensor.tmulLeft_apply, ← ContinuousLinearMap.id_apply (R₁ := ℂ) e,
      ← HilbertTensor.mapL_tmul] at ht
    refine ht.congr fun k ↦ ?_
    simp only [Function.comp_apply, HilbertTensor.tmulLeft_apply, defectPartialSum_tensorModel,
      HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]

/-- The defect operator of $\mathbf{W} \otimes I_E$ is $P_{\mathbb{C} e_1} \otimes I_E$. -/
theorem hasDefectOp_tensorModel (hadm : IsAdmissible b) :
    HasDefectOp b (tensorModel b hb E) (HilbertTensor.mapL (vacProj n) (.id ℂ E)) :=
  (hasDefectOp_iff_inner b (tensorModel b hb E)
      (HilbertTensor.mapL (vacProj n) (.id ℂ E))).mpr fun x y ↦
    (innerSL ℂ x).continuous.continuousAt.tendsto.comp
      (tendsto_defectPartialSum_tensorModel_apply b hb E hadm y)

/-- Explicit value $\Delta_{g^{-1}}(\mathbf{W} \otimes I_E, \mathbf{W}^* \otimes I_E) =
P_{\mathbb{C} e_1} \otimes I_E$. -/
theorem defectOp_tensorModel (hadm : IsAdmissible b) :
    defectOp b (tensorModel b hb E) = HilbertTensor.mapL (vacProj n) (.id ℂ E) :=
  defectOp_eq_of_hasDefectOp (hasDefectOp_tensorModel b hb E hadm)

private theorem berezinTerm_tensorModel_eq_mapL (α : FreeMonoid (Fin n)) :
    (b α : ℂ) • (wordOp (tensorModel b hb E) α * HilbertTensor.mapL (vacProj n) (.id ℂ E) *
        (wordOp (tensorModel b hb E) α)†) =
      HilbertTensor.mapL (InnerProductSpace.rankOne ℂ (fockBasisVec n α) (fockBasisVec n α))
        (.id ℂ E) := by
  rw [tensorModel_eq_includeLeft, ← HilbertTensor.includeLeftStarAlgHom_apply (vacProj n),
    ← HilbertTensor.includeLeftStarAlgHom_apply,
    ← berezinTerm_weightedLeftCreation_eq_rankOne b hb α]
  simp only [map_smul, map_mul, ← ContinuousLinearMap.star_eq_adjoint, map_star,
    wordOp_starAlgHom]

/-- Strong-operator resolution of the identity for the amplified universal model
$\mathbf{W} \otimes I_E$. -/
theorem hasSum_berezin_tensorModel_apply (ξ : HilbertTensor ℂ (FullFockSpace n) E) :
    HasSum (fun α ↦ ((b α : ℂ) • (wordOp (tensorModel b hb E) α *
        HilbertTensor.mapL (vacProj n) (.id ℂ E) *
        (wordOp (tensorModel b hb E) α)†)) ξ) ξ := by
  let P : FreeMonoid (Fin n) →
      (HilbertTensor ℂ (FullFockSpace n) E →L[ℂ] HilbertTensor ℂ (FullFockSpace n) E) :=
    fun α ↦ (b α : ℂ) • (wordOp (tensorModel b hb E) α *
      HilbertTensor.mapL (vacProj n) (.id ℂ E) * (wordOp (tensorModel b hb E) α)†)
  have hA : Tendsto (fun s : Finset (FreeMonoid (Fin n)) ↦ (∑ α ∈ s, P α) ξ)
      atTop (𝓝 ((ContinuousLinearMap.id ℂ (HilbertTensor ℂ (FullFockSpace n) E)) ξ)) := by
    refine tendsto_apply_of_dense_span_of_norm_le HilbertTensor.dense_span_tmul (C := 1)
      (fun s ↦ ?_) ?_ ξ
    · have hsum : ∑ α ∈ s, P α =
          HilbertTensor.includeLeftStarAlgHom ℂ (FullFockSpace n) E
            (∑ α ∈ s, InnerProductSpace.rankOne ℂ (fockBasisVec n α) (fockBasisVec n α)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [HilbertTensor.includeLeftStarAlgHom_apply]
        exact berezinTerm_tensorModel_eq_mapL b hb E α
      rw [hsum]
      exact ((isStarProjection_finset_sum_rankOne_fockBasisVec n s).map
        (HilbertTensor.includeLeftStarAlgHom ℂ (FullFockSpace n) E)).norm_le
    · rintro _ ⟨x, e, rfl⟩
      have ht : Tendsto (fun s : Finset (FreeMonoid (Fin n)) ↦
          ∑ α ∈ s, HilbertTensor.tmulLeft ℂ e (((b α : ℂ) •
            (wordOp (weightedLeftCreation b hb) α * vacProj n *
              (wordOp (weightedLeftCreation b hb) α)†)) x))
          atTop (𝓝 (HilbertTensor.tmulLeft ℂ e x)) :=
        (HilbertTensor.tmulLeft ℂ e).hasSum (hasSum_berezin_weightedLeftCreation_apply b hb x)
      rw [HilbertTensor.tmulLeft_apply,
        ← ContinuousLinearMap.id_apply (R₁ := ℂ) (HilbertTensor.tmul ℂ x e)] at ht
      refine ht.congr fun s ↦ ?_
      rw [sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [P, berezinTerm_tensorModel_eq_mapL, berezinTerm_weightedLeftCreation_eq_rankOne,
        HilbertTensor.tmulLeft_apply, HilbertTensor.mapL_tmul, ContinuousLinearMap.id_apply]
  exact hA.congr fun s ↦ sum_apply s P ξ

/-- The amplified universal model $\mathbf{W} \otimes I_E$ lies in the noncommutative domain
associated with an admissible function $g$. -/
theorem inNoncommDomain_tensorModel (hadm : IsAdmissible b) :
    InNoncommDomain b (tensorModel b hb E) := by
  have hproj : IsStarProjection (HilbertTensor.mapL (vacProj n) (.id ℂ E)) := by
    rw [← HilbertTensor.includeLeftStarAlgHom_apply]
    exact (vacProj_isStarProjection n).map
      (HilbertTensor.includeLeftStarAlgHom ℂ (FullFockSpace n) E)
  exact (inNoncommDomain_iff b (tensorModel b hb E)).mpr
    ⟨HilbertTensor.mapL (vacProj n) (.id ℂ E), hasDefectOp_tensorModel b hb E hadm,
      hproj.nonneg, 1, le_rfl,
      hasSum_wot_of_hasSum_apply (hasSum_berezin_tensorModel_apply b hb E)⟩

/-- The amplified universal model $\mathbf{W} \otimes I_E$ is a pure tuple in the noncommutative
domain associated with an admissible function $g$. -/
theorem isPureTuple_tensorModel (hadm : IsAdmissible b) :
    IsPureTuple b (tensorModel b hb E) := by
  refine (isPureTuple_iff b (tensorModel b hb E)).mpr
    ⟨inNoncommDomain_tensorModel b hb E hadm, ?_⟩
  rw [defectOp_tensorModel b hb E hadm]
  exact hasSum_wot_of_hasSum_apply (hasSum_berezin_tensorModel_apply b hb E)

end TensorModel

/-! ### Isometric Intertwiners and Co-Invariant Compressions -/

section IntertwinerGeneral

variable {n : ℕ} {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem wordOp_adjoint_intertwine_general {T : Fin n → (H →L[ℂ] H)}
    {S : Fin n → (K →L[ℂ] K)} (V : H →L[ℂ] K)
    (hV : ∀ i : Fin n, V ∘L (T i)† = (S i)† ∘L V) (α : FreeMonoid (Fin n)) :
    V ∘L (wordOp T α)† = (wordOp S α)† ∘L V := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | of_mul i α ih =>
    rw [wordOp_adjoint_mul, wordOp_adjoint_mul, wordOp_of, wordOp_of,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.comp_assoc, ih, ContinuousLinearMap.comp_assoc, hV i,
      ← ContinuousLinearMap.comp_assoc]

private theorem wordOp_conj_of_intertwine {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)}
    (V : H →L[ℂ] K) (hV : ∀ i : Fin n, V ∘L (T i)† = (S i)† ∘L V) (Δ : K →L[ℂ] K)
    (α : FreeMonoid (Fin n)) :
    V† ∘L (wordOp S α * Δ * (wordOp S α)†) ∘L V =
      wordOp T α * (V† ∘L Δ ∘L V) * (wordOp T α)† := by
  have h1 := wordOp_adjoint_intertwine_general V hV α
  have h2 : wordOp T α ∘L V† = V† ∘L wordOp S α := by
    simpa [ContinuousLinearMap.adjoint_comp] using congrArg ContinuousLinearMap.adjoint h1
  calc V† ∘L (wordOp S α * Δ * (wordOp S α)†) ∘L V
      = (V† ∘L wordOp S α) ∘L Δ ∘L ((wordOp S α)† ∘L V) := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = (wordOp T α ∘L V†) ∘L Δ ∘L (V ∘L (wordOp T α)†) := by rw [← h2, ← h1]
    _ = wordOp T α * (V† ∘L Δ ∘L V) * (wordOp T α)† := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]

private theorem defectPartialSum_of_isometry_intertwine_general {T : Fin n → (H →L[ℂ] H)}
    {S : Fin n → (K →L[ℂ] K)} (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap)
    (a : FreeMonoid (Fin n) → ℝ) (k : ℕ) :
    defectPartialSum a T k =
      V.toContinuousLinearMap† ∘L defectPartialSum a S k ∘L V.toContinuousLinearMap := by
  ext1 x
  simp only [defectPartialSum_def, ContinuousLinearMap.comp_apply, sum_apply, map_sum,
    smul_apply, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  have hc := wordOp_conj_of_intertwine V.toContinuousLinearMap hV 1 α
  rw [mul_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    V.adjoint_comp_self, mul_one] at hc
  exact ContinuousLinearMap.ext_iff.mp hc.symm x

private theorem hasDefectOp_of_isometry_intertwine_general {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)} {Δ : K →L[ℂ] K}
    (hΔ : HasDefectOp b S Δ) (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    HasDefectOp b T (V.toContinuousLinearMap† ∘L Δ ∘L V.toContinuousLinearMap) := by
  refine (hasDefectOp_iff_inner b T _).mpr fun x y ↦ ?_
  have hinner := (hasDefectOp_iff_inner b S Δ).mp hΔ (V x) (V y)
  simpa only [defectPartialSum_of_isometry_intertwine_general V hV,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap] using hinner

private theorem isPureTuple_of_isometry_intertwine_general {b : FreeMonoid (Fin n) → ℝ}
    {T : Fin n → (H →L[ℂ] H)} {S : Fin n → (K →L[ℂ] K)} (hS : IsPureTuple b S) (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    IsPureTuple b T := by
  have hΔT : HasDefectOp b T
      (V.toContinuousLinearMap† ∘L defectOp b S ∘L V.toContinuousLinearMap) :=
    hasDefectOp_of_isometry_intertwine_general hS.inNoncommDomain.hasDefectOp V hV
  have hΔT0 : 0 ≤ V.toContinuousLinearMap† ∘L defectOp b S ∘L V.toContinuousLinearMap :=
    isPositive_adjoint_conj hS.inNoncommDomain.defectOp_nonneg V.toContinuousLinearMap
  have hsum : HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
      ((b α : ℂ) • (wordOp T α *
        (V.toContinuousLinearMap† ∘L defectOp b S ∘L V.toContinuousLinearMap) *
        (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)) := by
    refine (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
      fun x y ↦ ?_).congr fun s ↦ ofCLM_sum s _
    have hinner := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp
      ((isPureTuple_iff b S).mp hS).2) (V x) (V y)
    have hVinner : ⟪V y, (ContinuousLinearMapWOT.ofCLM (1 : K →L[ℂ] K)) (V x)⟫_ℂ =
        ⟪y, (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)) x⟫_ℂ := by
      simp only [ContinuousLinearMapWOT.ofCLM_apply, one_apply_eq_self,
        LinearIsometry.inner_map_map]
    rw [hVinner] at hinner
    refine hinner.congr fun s ↦ ?_
    rw [← ofCLM_sum]
    simp only [ContinuousLinearMapWOT.ofCLM_apply, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← wordOp_conj_of_intertwine V.toContinuousLinearMap hV (defectOp b S) α,
      smul_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      LinearIsometry.coe_toContinuousLinearMap]
  refine (isPureTuple_iff b T).mpr
    ⟨(inNoncommDomain_iff b T).mpr ⟨_, hΔT, hΔT0, 1, le_rfl, hsum⟩, ?_⟩
  rwa [defectOp_eq_of_hasDefectOp hΔT]

/-- The range of an isometry intertwining $T_i^*$ with $S_i^*$ is a closed jointly co-invariant
subspace for $S$. -/
theorem isJointCoinvariant_range_of_isometry_intertwine {T : Fin n → (H →L[ℂ] H)}
    {S : Fin n → (K →L[ℂ] K)} (V : H →ₗᵢ[ℂ] K)
    (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† = (S i)† ∘L V.toContinuousLinearMap) :
    IsJointCoinvariant S (LinearMap.range V.toLinearMap) := by
  refine (isJointCoinvariant_iff S (LinearMap.range V.toLinearMap)).mpr ⟨?_, ?_⟩
  · change IsClosed (Set.range V)
    exact V.isometry.isClosedEmbedding.isClosed_range
  · rintro i _ ⟨x, rfl⟩
    exact ⟨(T i).adjoint x, ContinuousLinearMap.ext_iff.mp (hV i) x⟩

end IntertwinerGeneral

section ModelIntertwiner

variable {n : ℕ} {H : Type u} {E : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
variable (T : Fin n → (H →L[ℂ] H)) (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E)
variable (hV : ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
  HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint (.id ℂ E) ∘L V.toContinuousLinearMap)
include hV

/-- An operator intertwining $T_i^*$ with $W_i^* \otimes I_E$ intertwines all word adjoints
$T_\alpha^*$ with $W_\alpha^* \otimes I_E$. -/
theorem wordOp_adjoint_intertwine_of_intertwine (α : FreeMonoid (Fin n)) :
    V.toContinuousLinearMap ∘L (wordOp T α)† =
      HilbertTensor.mapL (wordOp (weightedLeftCreation b hb) α).adjoint (.id ℂ E) ∘L
        V.toContinuousLinearMap := by
  have hV' : ∀ i : Fin n,
      V.toContinuousLinearMap ∘L (T i)† = (tensorModel b hb E i)† ∘L V.toContinuousLinearMap :=
    fun i ↦ by rw [HilbertTensor.adjoint_mapL_id_right]; exact hV i
  simpa only [tensorModel, wordOp_mapL_id, HilbertTensor.adjoint_mapL_id_right] using
    wordOp_adjoint_intertwine_general V.toContinuousLinearMap hV' α

/-- Defect partial sums of a tuple intertwined by an isometry $V$ into $\mathbf{W} \otimes I_E$
equal the compression $V^* \Delta_k(\mathbf{W} \otimes I_E) V$. -/
theorem defectPartialSum_of_isometry_intertwine (a : FreeMonoid (Fin n) → ℝ) (k : ℕ) :
    defectPartialSum a T k =
      V.toContinuousLinearMap† ∘L defectPartialSum a (tensorModel b hb E) k ∘L
        V.toContinuousLinearMap :=
  defectPartialSum_of_isometry_intertwine_general V
    (fun i ↦ by rw [HilbertTensor.adjoint_mapL_id_right]; exact hV i) a k

/-- Strong-operator convergence of the defect partial sums of a tuple intertwined by an isometry
$V$ into $\mathbf{W} \otimes I_E$. -/
theorem tendsto_defectPartialSum_of_isometry_intertwine_apply (hadm : IsAdmissible b) (x : H) :
    Tendsto (fun k ↦ defectPartialSum (formalInv b) T k x) atTop
      (𝓝 ((V.toContinuousLinearMap† ∘L HilbertTensor.mapL (vacProj n) (.id ℂ E) ∘L
        V.toContinuousLinearMap) x)) := by
  have ht := V.toContinuousLinearMap†.continuous.continuousAt.tendsto.comp
    (tendsto_defectPartialSum_tensorModel_apply b hb E hadm (V x))
  refine ht.congr fun k ↦ ?_
  rw [defectPartialSum_of_isometry_intertwine b hb T V hV]; rfl

/-- The defect operator of a tuple intertwined by an isometry $V$ into $\mathbf{W} \otimes I_E$
is $V^* (P_{\mathbb{C} e_1} \otimes I_E) V$. -/
theorem hasDefectOp_of_isometry_intertwine (hadm : IsAdmissible b) :
    HasDefectOp b T (V.toContinuousLinearMap† ∘L HilbertTensor.mapL (vacProj n) (.id ℂ E) ∘L
      V.toContinuousLinearMap) :=
  hasDefectOp_of_isometry_intertwine_general (hasDefectOp_tensorModel b hb E hadm) V
    (fun i ↦ by rw [HilbertTensor.adjoint_mapL_id_right]; exact hV i)

/-- Explicit defect operator formula for a tuple intertwined by an isometry into
$\mathbf{W} \otimes I_E$. -/
theorem defectOp_of_isometry_intertwine (hadm : IsAdmissible b) :
    defectOp b T = V.toContinuousLinearMap† ∘L HilbertTensor.mapL (vacProj n) (.id ℂ E) ∘L
      V.toContinuousLinearMap :=
  defectOp_eq_of_hasDefectOp (hasDefectOp_of_isometry_intertwine b hb T V hV hadm)

/-- Any tuple intertwined by an isometry into $\mathbf{W} \otimes I_E$ is a pure tuple in
$\mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
theorem isPureTuple_of_isometry_intertwine (hadm : IsAdmissible b) : IsPureTuple b T :=
  isPureTuple_of_isometry_intertwine_general (isPureTuple_tensorModel b hb E hadm) V
    (fun i ↦ by rw [HilbertTensor.adjoint_mapL_id_right]; exact hV i)

end ModelIntertwiner

section CoinvCompression

variable {n : ℕ} {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Compression $P_M T_i |_M$ of an operator tuple $T$ to a subspace $M$ admitting an orthogonal
projection. -/
noncomputable def coinvCompression (T : Fin n → (K →L[ℂ] K)) (M : Submodule ℂ K)
    [M.HasOrthogonalProjection] (i : Fin n) : M →L[ℂ] M :=
  M.orthogonalProjectionOnto ∘L T i ∘L M.subtypeL

/-- Definitional unfolding of `coinvCompression`. -/
theorem coinvCompression_def (T : Fin n → (K →L[ℂ] K)) (M : Submodule ℂ K)
    [M.HasOrthogonalProjection] (i : Fin n) :
    coinvCompression T M i = M.orthogonalProjectionOnto ∘L T i ∘L M.subtypeL := by rfl

/-- Evaluation of `coinvCompression T M i` at a vector in $M$. -/
@[simp] theorem coinvCompression_apply (T : Fin n → (K →L[ℂ] K)) (M : Submodule ℂ K)
    [M.HasOrthogonalProjection] (i : Fin n) (x : M) :
    coinvCompression T M i x = M.orthogonalProjectionOnto (T i x) := by rfl

variable [CompleteSpace K]

/-- On a jointly co-invariant closed subspace $M$, the adjoint of the compression
$P_M T_i |_M$ equals the restriction of $T_i^*$ to $M$. -/
theorem coinvCompression_adjoint_eq_restrict (T : Fin n → (K →L[ℂ] K)) {M : Submodule ℂ K}
    [CompleteSpace M] (hM : IsJointCoinvariant T M) (i : Fin n) (x : M) :
    ((coinvCompression T M i).adjoint x : K) = (T i).adjoint (x : K) := by
  have hadj : (coinvCompression T M i).adjoint =
      M.orthogonalProjectionOnto ∘L (T i).adjoint ∘L M.subtypeL := by
    rw [coinvCompression_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      Submodule.adjoint_subtypeL, Submodule.adjoint_orthogonalProjectionOnto,
      ContinuousLinearMap.comp_assoc]
  rw [hadj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  let y : M := ⟨(T i).adjoint (x : K), ((isJointCoinvariant_iff T M).mp hM).2 i x x.2⟩
  change ((M.orthogonalProjectionOnto (y : K) : M) : K) = (y : K)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]

/-- The inclusion of a jointly co-invariant closed subspace intertwines the adjoints of the
compression with $T_i^*$. -/
theorem subtypeL_comp_coinvCompression_adjoint (T : Fin n → (K →L[ℂ] K)) {M : Submodule ℂ K}
    [CompleteSpace M] (hM : IsJointCoinvariant T M) (i : Fin n) :
    M.subtypeL ∘L (coinvCompression T M i)† = (T i)† ∘L M.subtypeL := by
  ext x; exact coinvCompression_adjoint_eq_restrict T hM i x

/-- The compression of a pure tuple to any jointly co-invariant closed subspace is again pure. -/
theorem isPureTuple_coinvCompression {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (K →L[ℂ] K)}
    (hT : IsPureTuple b T) {M : Submodule ℂ K} [CompleteSpace M] (hM : IsJointCoinvariant T M) :
    IsPureTuple b (coinvCompression T M) :=
  isPureTuple_of_isometry_intertwine_general hT M.subtypeₗᵢ fun i ↦
    subtypeL_comp_coinvCompression_adjoint T hM i

end CoinvCompression

/-! ### Noncommutative Berezin Kernel and Universal Model Characterization -/

section UniversalModelTheorem

variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

/-- The noncommutative Berezin kernel $K_{g,T}$ intertwines $T_i^*$ with
$W_i^* \otimes I_{\mathcal{D}}$. -/
theorem berezinKernel_intertwines (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T)
    (i : Fin n) :
    berezinKernel b hb.nonneg T hT ∘L (T i)† =
      HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) ∘L
        berezinKernel b hb.nonneg T hT := by
  ext1 h
  refine ext_inner_fockBasisVec_tmul fun α d ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_berezinKernel_tmul, ← HilbertTensor.adjoint_mapL_id_right,
    ContinuousLinearMap.adjoint_inner_right, HilbertTensor.mapL_tmul,
    ContinuousLinearMap.id_apply, weightedLeftCreation_apply_basis, HilbertTensor.smul_tmul',
    inner_smul_left, Complex.conj_ofReal, inner_berezinKernel_tmul]
  have hword : (wordOp T α).adjoint ((T i).adjoint h) =
      (wordOp T (FreeMonoid.of i * α)).adjoint h := by
    rw [wordOp_adjoint_mul, wordOp_of, mul_apply_eq_comp]
  rw [hword, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (hb.nonneg α) (hb.nonneg _)),
    div_mul_cancel₀ _ (hb.pos _).ne']

/-- For a pure tuple $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$, the noncommutative Berezin
kernel $K_{g,T}$ is an isometry. -/
theorem berezinKernel_isometry_of_isPure (T : Fin n → (H →L[ℂ] H)) (hT : IsPureTuple b T) :
    Isometry (berezinKernel b hb.nonneg T hT.inNoncommDomain) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_berezinKernel_apply_of_isPure b hb.nonneg T hT)

/-- The noncommutative Berezin kernel of a pure tuple, bundled as a linear isometry. -/
noncomputable def berezinLinearIsometry (T : Fin n → (H →L[ℂ] H)) (hT : IsPureTuple b T) :
    H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) where
  toLinearMap := (berezinKernel b hb.nonneg T hT.inNoncommDomain).toLinearMap
  norm_map' := norm_berezinKernel_apply_of_isPure b hb.nonneg T hT

/-- Evaluation of `berezinLinearIsometry` agrees with `berezinKernel`. -/
@[simp] theorem berezinLinearIsometry_apply (T : Fin n → (H →L[ℂ] H)) (hT : IsPureTuple b T)
    (h : H) :
    berezinLinearIsometry b hb T hT h =
      berezinKernel b hb.nonneg T hT.inNoncommDomain h := by rfl

/-- The underlying continuous linear map of `berezinLinearIsometry` is `berezinKernel`. -/
@[simp] theorem toContinuousLinearMap_berezinLinearIsometry (T : Fin n → (H →L[ℂ] H))
    (hT : IsPureTuple b T) :
    (berezinLinearIsometry b hb T hT).toContinuousLinearMap =
      berezinKernel b hb.nonneg T hT.inNoncommDomain := by
  ext h; rfl

/-- The linear-isometry Berezin kernel intertwines $T_i^*$ with $W_i^* \otimes I_{\mathcal{D}}$. -/
theorem berezinLinearIsometry_intertwines (T : Fin n → (H →L[ℂ] H)) (hT : IsPureTuple b T)
    (i : Fin n) :
    (berezinLinearIsometry b hb T hT).toContinuousLinearMap ∘L (T i)† =
      HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint (.id ℂ (defectSpace b T)) ∘L
        (berezinLinearIsometry b hb T hT).toContinuousLinearMap := by
  rw [toContinuousLinearMap_berezinLinearIsometry]
  exact berezinKernel_intertwines b hb T hT.inNoncommDomain i

/-- A tuple $T$ admits $\mathbf{W}$ as a universal model if and only if $T$ is a pure tuple in
$\mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
theorem hasUniversalModel_iff_isPureTuple (hadm : IsAdmissible b) (T : Fin n → (H →L[ℂ] H)) :
    HasUniversalModel b hb T ↔ IsPureTuple b T := by
  constructor
  · intro hmod
    obtain ⟨E, _, _, _, V, hV⟩ := (hasUniversalModel_iff b hb T).mp hmod
    exact isPureTuple_of_isometry_intertwine b hb T V hV hadm
  · intro hT
    exact (hasUniversalModel_iff b hb T).mpr
      ⟨defectSpace b T, inferInstance, inferInstance,
        (isClosed_defectSpace b T).completeSpace_coe,
        berezinLinearIsometry b hb T hT, berezinLinearIsometry_intertwines b hb T hT⟩

/-- Universal model theorem for admissible noncommutative domains: $T$ is modeled by the
restriction of $\mathbf{W}^* \otimes I_{\mathcal{D}}$ to a jointly co-invariant subspace if and
only if $T$ is pure in $\mathcal{D}_{g^{-1}}(\mathcal{H})$, in which case the Berezin kernel
$K_{g,T}$ is an intertwining isometry with jointly co-invariant closed range. -/
theorem theorem_universal_model (hadm : IsAdmissible b) (T : Fin n → (H →L[ℂ] H)) :
    (HasUniversalModel b hb T ↔ IsPureTuple b T) ∧
      (∀ hT : IsPureTuple b T,
        Isometry (berezinKernel b hb.nonneg T hT.inNoncommDomain) ∧
          (∀ i : Fin n,
            berezinKernel b hb.nonneg T hT.inNoncommDomain ∘L (T i)† =
              HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint
                (.id ℂ (defectSpace b T)) ∘L
                berezinKernel b hb.nonneg T hT.inNoncommDomain) ∧
          IsJointCoinvariant (tensorModel b hb (defectSpace b T))
            (LinearMap.range (berezinLinearIsometry b hb T hT).toLinearMap)) := by
  refine ⟨hasUniversalModel_iff_isPureTuple b hb hadm T, fun hT ↦
    ⟨berezinKernel_isometry_of_isPure b hb T hT,
      berezinKernel_intertwines b hb T hT.inNoncommDomain, ?_⟩⟩
  refine isJointCoinvariant_range_of_isometry_intertwine (T := T)
    (berezinLinearIsometry b hb T hT) fun i ↦ ?_
  rw [HilbertTensor.adjoint_mapL_id_right]
  exact berezinLinearIsometry_intertwines b hb T hT i

end UniversalModelTheorem

end Papers.arxiv_2404_09073
