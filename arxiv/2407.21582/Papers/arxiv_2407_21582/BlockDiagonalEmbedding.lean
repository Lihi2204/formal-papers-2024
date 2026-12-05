module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Kuzma, Sushil Singla, "Non-linear
   classification of finite-dimensional simple $C^*$-algebras", arXiv:2407.21582,
   https://arxiv.org/abs/2407.21582. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21582.Classification

/-!
# Finite-Dimensional Complex $C^*$-Algebra Decomposition & Block-Diagonal Embedding

This module establishes the finite-dimensional complex $C^*$-algebra product decomposition and
isometric block-diagonal embedding needed for **Concluding Remark 4(C)** (`\label{remark:simple}`,
`main.tex:458-460`) of Bojan Kuzma and Sushil Singla, *Non-linear classification of
finite-dimensional simple $C^*$-algebras* (`arXiv:2407.21582`), proved under standard Lean axioms:

- `exists_isometric_starAlgEquiv_pi_matrix_complex`: every finite-dimensional unital complex
  $C^*$-algebra `A` is isometrically `ℂ`-`⋆`-isomorphic to
  `∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ`
  (`n j ≥ 1`).
- `blockDiagLin`, `blockDiagMatrix`, `norm_blockDiagMatrix`,
  `spatialOrthoDigraph_outNeighborSet_smul`, `outNeighborSet_blockDiag_ssubset_iff`: isometric
  block-diagonal embedding of `⊕_{j=1}^ℓ M_{n_j}(ℂ)` into `M_N(ℂ)` (`N = ∑ j, n j`) preserving
  and reflecting strict out-neighborhood inclusions.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21582

open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix


/-! ### Section 1: Finite-Dimensional Complex $C^*$-Algebra Product Decomposition -/

section ComplexSemisimpleWedderburn

@[instance_reducible]
private def cornerCStarAlgebra {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p) :
    CStarAlgebra hp.isIdempotentElem.Corner :=
  let he := hp.isIdempotentElem
  let hclosed : IsClosed (Subsemigroup.corner p : Set A) := by
    have hset : (Subsemigroup.corner p : Set A) =
        {x : A | p * x = x} ∩ {x : A | x * p = x} := by
      ext x
      exact Subsemigroup.mem_corner_iff he
    rw [hset]
    exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  let hstar_mem : ∀ x : he.Corner, star x.1 ∈ Subsemigroup.corner p := fun x ↦ by
    rw [Subsemigroup.mem_corner_iff he]
    have hx := (Subsemigroup.mem_corner_iff he).mp x.2
    refine ⟨?_, ?_⟩
    · calc p * star x.1 = star p * star x.1 := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (x.1 * p) := (star_mul x.1 p).symm
        _ = star x.1 := by rw [hx.2]
    · calc star x.1 * p = star x.1 * star p := by rw [hp.isSelfAdjoint.star_eq]
        _ = star (p * x.1) := (star_mul p x.1).symm
        _ = star x.1 := by rw [hx.1]
  let hNR : NormedRing he.Corner :=
    { (inferInstance : Ring he.Corner) with
      norm := fun x ↦ ‖x.1‖
      dist := fun x y ↦ dist x.1 y.1
      dist_self := fun x ↦ dist_self x.1
      dist_comm := fun x y ↦ dist_comm x.1 y.1
      dist_triangle := fun x y z ↦ dist_triangle x.1 y.1 z.1
      edist_dist := fun x y ↦ edist_dist x.1 y.1
      eq_of_dist_eq_zero := fun h ↦ Subtype.ext (eq_of_dist_eq_zero h)
      dist_eq := fun x y ↦ by
        rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
        rfl
      norm_mul_le := fun x y ↦ norm_mul_le x.1 y.1 }
  let hSR : StarRing he.Corner :=
    { star := fun x ↦ ⟨star x.1, hstar_mem x⟩
      star_involutive := fun x ↦ Subtype.ext (star_star x.1)
      star_mul := fun x y ↦ Subtype.ext (star_mul x.1 y.1)
      star_add := fun x y ↦ Subtype.ext (star_add x.1 y.1) }
  let hCS : CompleteSpace he.Corner := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have huA : CauchySeq (fun n ↦ (u n).1) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete huA
    have ha_mem : a ∈ Subsemigroup.corner p :=
      hclosed.mem_of_tendsto ha (Filter.Eventually.of_forall fun n ↦ (u n).2)
    let lim : he.Corner := ⟨a, ha_mem⟩
    refine ⟨lim, ?_⟩
    rw [Metric.tendsto_atTop] at ha ⊢
    exact ha
  let hCSR : CStarRing he.Corner :=
    { norm_mul_self_le := fun x ↦ (CStarRing.norm_star_mul_self (x := x.1)).symm.le }
  let hNA : NormedAlgebra ℂ he.Corner :=
    { (inferInstance : Algebra ℂ he.Corner) with
      norm_smul_le := fun z x ↦ norm_smul_le z x.1 }
  let hSM : StarModule ℂ he.Corner :=
    { star_smul := fun z x ↦ Subtype.ext (star_smul z x.1) }
  { toNormedRing := hNR
    toStarRing := hSR
    toCompleteSpace := hCS
    toCStarRing := hCSR
    toNormedAlgebra := hNA
    toStarModule := hSM }

private theorem star_mul_self_ne_zero_cstar {A : Type*} [CStarAlgebra A] {a : A} (ha : a ≠ 0) :
    star a * a ≠ 0 := fun h0 ↦ by
  have hnorm : ‖a‖ * ‖a‖ = 0 := by rw [← CStarRing.norm_star_mul_self, h0, norm_zero]
  exact ha (norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))

private def splitCentralStarProjection {A : Type*} [CStarAlgebra A] {z z' : A}
    (hz : IsStarProjection z) (hz' : IsStarProjection z')
    (hsum : z + z' = 1) (hzz' : z * z' = 0) (hz'z : z' * z = 0)
    (hcomm : ∀ x : A, z * x = x * z) :
    let _ := cornerCStarAlgebra hz
    let _ := cornerCStarAlgebra hz'
    A ≃⋆ₐ[ℂ] hz.isIdempotentElem.Corner × hz'.isIdempotentElem.Corner := by
  let _ : CStarAlgebra hz.isIdempotentElem.Corner := cornerCStarAlgebra hz
  let _ : CStarAlgebra hz'.isIdempotentElem.Corner := cornerCStarAlgebra hz'
  have hcomm' : ∀ x : A, z' * x = x * z' := fun x ↦ by
    have hz'_eq : z' = 1 - z := eq_sub_of_add_eq' hsum
    rw [hz'_eq, sub_mul, mul_sub, one_mul, mul_one, hcomm x]
  have hcomp_z : ∀ x : A, (hz.isIdempotentElem.compress x).1 = z * x := fun x ↦ by
    rw [IsIdempotentElem.val_compress, mul_assoc, ← hcomm x, ← mul_assoc,
      hz.isIdempotentElem.eq]
  have hcomp_z' : ∀ x : A, (hz'.isIdempotentElem.compress x).1 = z' * x := fun x ↦ by
    rw [IsIdempotentElem.val_compress, mul_assoc, ← hcomm' x, ← mul_assoc,
      hz'.isIdempotentElem.eq]
  refine
    { toFun := fun x ↦ (hz.isIdempotentElem.compress x, hz'.isIdempotentElem.compress x)
      invFun := fun p ↦ p.1.1 + p.2.1
      left_inv := fun x ↦ by
        dsimp only
        rw [hcomp_z, hcomp_z', ← add_mul, hsum, one_mul]
      right_inv := fun ⟨u, v⟩ ↦ by
        have hu := (Subsemigroup.mem_corner_iff hz.isIdempotentElem).mp u.2
        have hv := (Subsemigroup.mem_corner_iff hz'.isIdempotentElem).mp v.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (hz.isIdempotentElem.compress (u.1 + v.1)).1 = u.1
          rw [hcomp_z, mul_add, hu.1, ← hv.1, ← mul_assoc, hzz', zero_mul, add_zero]
        · change (hz'.isIdempotentElem.compress (u.1 + v.1)).1 = v.1
          rw [hcomp_z', mul_add, ← hu.1, ← mul_assoc, hz'z, zero_mul, zero_add, hv.1]
      map_mul' := fun x y ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (hz.isIdempotentElem.compress (x * y)).1 =
            (hz.isIdempotentElem.compress x).1 * (hz.isIdempotentElem.compress y).1
          rw [hcomp_z, hcomp_z, hcomp_z]
          calc z * (x * y) = (z * z) * x * y := by
                rw [hz.isIdempotentElem.eq, mul_assoc]
            _ = z * (z * x) * y := by simp only [mul_assoc]
            _ = z * (x * z) * y := by rw [hcomm x]
            _ = (z * x) * (z * y) := by simp only [mul_assoc]
        · change (hz'.isIdempotentElem.compress (x * y)).1 =
            (hz'.isIdempotentElem.compress x).1 * (hz'.isIdempotentElem.compress y).1
          rw [hcomp_z', hcomp_z', hcomp_z']
          calc z' * (x * y) = (z' * z') * x * y := by
                rw [hz'.isIdempotentElem.eq, mul_assoc]
            _ = z' * (z' * x) * y := by simp only [mul_assoc]
            _ = z' * (x * z') * y := by rw [hcomm' x]
            _ = (z' * x) * (z' * y) := by simp only [mul_assoc]
      map_add' := fun x y ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (hz.isIdempotentElem.compress (x + y)).1 =
            (hz.isIdempotentElem.compress x).1 + (hz.isIdempotentElem.compress y).1
          rw [hcomp_z, hcomp_z, hcomp_z, mul_add]
        · change (hz'.isIdempotentElem.compress (x + y)).1 =
            (hz'.isIdempotentElem.compress x).1 + (hz'.isIdempotentElem.compress y).1
          rw [hcomp_z', hcomp_z', hcomp_z', mul_add]
      map_smul' := fun c x ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (hz.isIdempotentElem.compress (c • x)).1 =
            c • (hz.isIdempotentElem.compress x).1
          rw [hcomp_z, hcomp_z]
          exact mul_smul_comm c z x
        · change (hz'.isIdempotentElem.compress (c • x)).1 =
            c • (hz'.isIdempotentElem.compress x).1
          rw [hcomp_z', hcomp_z']
          exact mul_smul_comm c z' x
      map_star' := fun x ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (hz.isIdempotentElem.compress (star x)).1 =
            star (hz.isIdempotentElem.compress x).1
          rw [hcomp_z, hcomp_z, star_mul, hz.isSelfAdjoint.star_eq, hcomm (star x)]
        · change (hz'.isIdempotentElem.compress (star x)).1 =
            star (hz'.isIdempotentElem.compress x).1
          rw [hcomp_z', hcomp_z', star_mul, hz'.isSelfAdjoint.star_eq, hcomm' (star x)] }

private def prodSumStarAlgEquiv {ℓ₁ ℓ₂ : ℕ} {n₁ : Fin ℓ₁ → ℕ} {n₂ : Fin ℓ₂ → ℕ} :
    ((∀ i : Fin ℓ₁, Matrix (Fin (n₁ i)) (Fin (n₁ i)) ℂ) ×
      (∀ j : Fin ℓ₂, Matrix (Fin (n₂ j)) (Fin (n₂ j)) ℂ)) ≃⋆ₐ[ℂ]
      ∀ s : Fin ℓ₁ ⊕ Fin ℓ₂,
        Matrix (Fin (Sum.elim n₁ n₂ s)) (Fin (Sum.elim n₁ n₂ s)) ℂ where
  toFun p s := match s with
    | Sum.inl i => p.1 i
    | Sum.inr j => p.2 j
  invFun g := (fun i ↦ g (Sum.inl i), fun j ↦ g (Sum.inr j))
  left_inv _ := rfl
  right_inv g := funext fun s ↦ by cases s <;> rfl
  map_mul' _ _ := funext fun s ↦ by cases s <;> rfl
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl
  map_smul' _ _ := funext fun s ↦ by cases s <;> rfl
  map_star' _ := funext fun s ↦ by cases s <;> rfl

private def reidxSqMatrix {a b : ℕ} (h : a = b)
    (M : Matrix (Fin a) (Fin a) ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  fun r c ↦ M ⟨r.1, Nat.lt_of_lt_of_eq r.2 h.symm⟩ ⟨c.1, Nat.lt_of_lt_of_eq c.2 h.symm⟩

private def sumFinStarAlgEquiv {ℓ₁ ℓ₂ : ℕ} (m : Fin ℓ₁ ⊕ Fin ℓ₂ → ℕ) :
    (∀ s : Fin ℓ₁ ⊕ Fin ℓ₂, Matrix (Fin (m s)) (Fin (m s)) ℂ) ≃⋆ₐ[ℂ]
      ∀ k : Fin (ℓ₁ + ℓ₂),
        Matrix (Fin (m (finSumFinEquiv.symm k))) (Fin (m (finSumFinEquiv.symm k))) ℂ where
  toFun g k := g (finSumFinEquiv.symm k)
  invFun f s :=
    reidxSqMatrix (congrArg m (finSumFinEquiv.symm_apply_apply s)) (f (finSumFinEquiv s))
  left_inv g := funext fun s ↦ by
    have hgen : ∀ {s' s : Fin ℓ₁ ⊕ Fin ℓ₂} (_ : s' = s) (hm : m s' = m s),
        reidxSqMatrix hm (g s') = g s := by
      rintro _ _ rfl _
      exact Matrix.ext fun _ _ ↦ rfl
    exact hgen (finSumFinEquiv.symm_apply_apply s) _
  right_inv f := funext fun k ↦ by
    have hgen' : ∀ {k' k : Fin (ℓ₁ + ℓ₂)} (_ : k' = k)
        (hm : m (finSumFinEquiv.symm k') = m (finSumFinEquiv.symm k)),
        reidxSqMatrix hm (f k') = f k := by
      rintro _ _ rfl _
      exact Matrix.ext fun _ _ ↦ rfl
    exact hgen' (finSumFinEquiv.apply_symm_apply k) _
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private theorem exists_starAlgEquiv_pi_matrix_complex_aux :
    ∀ (d : ℕ) (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A],
      Module.finrank ℂ A ≤ d →
      ∃ (ℓ : ℕ) (n : Fin ℓ → ℕ) (_ : ∀ j, NeZero (n j)),
        Nonempty (A ≃⋆ₐ[ℂ] ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) := by
  intro d
  induction d with
  | zero =>
    intro A _ _ hle
    have h0 : Module.finrank ℂ A = 0 := Nat.eq_zero_of_le_zero hle
    have : Subsingleton A := Module.finrank_zero_iff.mp h0
    refine ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, ⟨?_⟩⟩
    exact
      { toFun := fun _ j ↦ Fin.elim0 j
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ _
        right_inv := fun f ↦ funext fun j ↦ Fin.elim0 j
        map_mul' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
        map_add' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
        map_smul' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
        map_star' := fun _ ↦ funext fun j ↦ Fin.elim0 j }
  | succ d ih =>
    intro A _ _ hle
    by_cases hsub : Subsingleton A
    · refine ⟨0, Fin.elim0, fun j ↦ Fin.elim0 j, ⟨?_⟩⟩
      exact
        { toFun := fun _ j ↦ Fin.elim0 j
          invFun := fun _ ↦ 0
          left_inv := fun x ↦ Subsingleton.elim _ _
          right_inv := fun f ↦ funext fun j ↦ Fin.elim0 j
          map_mul' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
          map_add' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
          map_smul' := fun _ _ ↦ funext fun j ↦ Fin.elim0 j
          map_star' := fun _ ↦ funext fun j ↦ Fin.elim0 j }
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
      by_cases hsimple : IsSimpleRing A
      · obtain ⟨n₀, hn₀, φ₀, _⟩ :=
          exists_isometric_starAlgEquiv_matrix_complex_of_isSimpleRing (A := A)
        refine ⟨1, fun _ ↦ n₀, fun _ ↦ hn₀, ⟨φ₀.trans ?_⟩⟩
        exact
          { toFun := fun M _ ↦ M
            invFun := fun f ↦ f 0
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ funext fun j ↦ by fin_cases j; rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            map_star' := fun _ ↦ rfl }
      · have ⟨I, hI_bot, hI_top⟩ : ∃ I : TwoSidedIdeal A, I ≠ ⊥ ∧ I ≠ ⊤ := by
          by_contra hall
          push Not at hall
          exact hsimple (IsSimpleRing.of_eq_bot_or_eq_top fun I ↦
            or_iff_not_imp_left.mpr (hall I))
        let _ : CStarAlgebra.RealCStarAlgebra A := CStarAlgebra.RealCStarAlgebra.ofCStarAlgebra A
        have : FiniteDimensional ℝ A := .trans ℝ ℂ A
        obtain ⟨m, p, hp, hp_ne, hp_orth, hp_sum, hp_div⟩ :=
          CStarAlgebra.RealCStarAlgebra.exists_complete_orthogonal_division_starProjections (A := A)
        classical
        let S : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ∈ I
        let S' : Finset (Fin m) := Finset.univ.filter fun i ↦ p i ∉ I
        have hdisj : Disjoint S S' := by
          rw [Finset.disjoint_left]
          intro i hiS hiS'
          exact (Finset.mem_filter.mp hiS').2 (Finset.mem_filter.mp hiS).2
        have hunion : S ∪ S' = Finset.univ := by
          ext i; simp only [S, S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (em _)
        let z : A := ∑ i ∈ S, p i
        let z' : A := ∑ i ∈ S', p i
        have hsum_zz' : z + z' = 1 := by
          dsimp [z, z']
          rw [← Finset.sum_union hdisj, hunion, hp_sum]
        have horth_sub : ∀ T : Finset (Fin m), IsStarProjection (∑ i ∈ T, p i) := fun T ↦ by
          refine ⟨?_, ?_⟩
          · change (∑ i ∈ T, p i) * (∑ j ∈ T, p j) = ∑ i ∈ T, p i
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · exact (hp i).isIdempotentElem.eq
            · intro j _ hji; exact hp_orth i j hji.symm
            · intro hi'; exact absurd hi hi'
          · change star (∑ i ∈ T, p i) = ∑ i ∈ T, p i
            rw [star_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (hp i).isSelfAdjoint.star_eq
        have hz_proj : IsStarProjection z := horth_sub S
        have hz'_proj : IsStarProjection z' := horth_sub S'
        have hzz' : z * z' = 0 := by
          dsimp [z, z']
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i hiS ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun j hjS' ↦ hp_orth i j fun hij ↦ ?_
          subst hij
          exact Finset.disjoint_left.mp hdisj hiS hjS'
        have hz'z : z' * z = 0 := by
          have := congrArg star hzz'
          rwa [star_mul, hz_proj.isSelfAdjoint.star_eq, hz'_proj.isSelfAdjoint.star_eq,
            star_zero] at this
        have hS_nonempty : S.Nonempty := by
          obtain ⟨x₀, hx₀I, hx₀_ne : x₀ ≠ 0⟩ :=
            IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hI_bot : ⊥ < I)
          have ⟨i₀, hi₀⟩ : ∃ i : Fin m, x₀ * p i ≠ 0 := by
            by_contra hall
            push Not at hall
            have hx0 : x₀ = 0 := by
              calc x₀ = x₀ * 1 := (mul_one x₀).symm
                _ = x₀ * ∑ i : Fin m, p i := by rw [hp_sum]
                _ = ∑ i : Fin m, x₀ * p i := Finset.mul_sum _ _ _
                _ = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
            exact hx₀_ne hx0
          let a : A := star (x₀ * p i₀) * (x₀ * p i₀)
          have ha_ne : a ≠ 0 := star_mul_self_ne_zero_cstar hi₀
          have ha_mem_c : a ∈ Subsemigroup.corner (p i₀) := by
            rw [Subsemigroup.mem_corner_iff (hp i₀).isIdempotentElem]
            have hp_st : p i₀ * star (x₀ * p i₀) = star (x₀ * p i₀) := by
              simp [star_mul, (hp i₀).isSelfAdjoint.star_eq, ← mul_assoc,
                (hp i₀).isIdempotentElem.eq]
            refine ⟨by dsimp [a]; rw [← mul_assoc, hp_st],
              by dsimp [a]; simp [mul_assoc, (hp i₀).isIdempotentElem.eq]⟩
          have ha_I : a ∈ I := by
            dsimp [a]
            exact I.mul_mem_left _ _ (I.mul_mem_right _ _ hx₀I)
          let aC : (hp i₀).isIdempotentElem.Corner := ⟨a, ha_mem_c⟩
          have haC_ne : aC ≠ 0 := fun h0 ↦ ha_ne (congrArg Subtype.val h0)
          obtain ⟨uC, huC⟩ := hp_div i₀ aC haC_ne
          let invC : (hp i₀).isIdempotentElem.Corner := (uC⁻¹ : _ˣ)
          have hp_eq : a * invC.1 = p i₀ := by
            have h1 : (aC * invC).1 = p i₀ := by
              have h := congrArg (fun w : (hp i₀).isIdempotentElem.Corner ↦ w.1) uC.mul_inv
              simpa [invC, huC] using h
            exact h1
          have hpi₀_I : p i₀ ∈ I := hp_eq ▸ I.mul_mem_right _ _ ha_I
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi₀_I⟩⟩
        have hS'_nonempty : S'.Nonempty := by
          by_contra hS'_empty
          rw [Finset.not_nonempty_iff_eq_empty] at hS'_empty
          have hS_univ : S = Finset.univ := by simpa [hS'_empty] using hunion
          have hsum_I : ∀ (T : Finset (Fin m)), (∀ i ∈ T, p i ∈ I) → ∑ i ∈ T, p i ∈ I :=
            fun T ↦ Finset.induction_on T (fun _ ↦ by simp [I.zero_mem])
              fun i s hi ihsum hT ↦ by
                rw [Finset.sum_insert hi]
                exact I.add_mem (hT i (Finset.mem_insert_self i s))
                  (ihsum fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
          have h1_I : (1 : A) ∈ I := by
            rw [← hp_sum, ← hS_univ]
            exact hsum_I S fun i hi ↦ (Finset.mem_filter.mp hi).2
          exact hI_top (I.one_mem_iff.mp h1_I)
        have hz_ne : z ≠ 0 := by
          obtain ⟨i₀, hi₀⟩ := hS_nonempty
          intro hz0
          have hmul : z * p i₀ = p i₀ := by
            dsimp [z]
            rw [Finset.sum_mul, Finset.sum_eq_single i₀]
            · exact (hp i₀).isIdempotentElem.eq
            · intro j _ hji; exact hp_orth j i₀ hji
            · intro h; exact absurd hi₀ h
          rw [hz0, zero_mul] at hmul
          exact hp_ne i₀ hmul.symm
        have hz'_ne : z' ≠ 0 := by
          obtain ⟨j₀, hj₀⟩ := hS'_nonempty
          intro hz'0
          have hmul : z' * p j₀ = p j₀ := by
            dsimp [z']
            rw [Finset.sum_mul, Finset.sum_eq_single j₀]
            · exact (hp j₀).isIdempotentElem.eq
            · intro k _ hkj; exact hp_orth k j₀ hkj
            · intro h; exact absurd hj₀ h
          rw [hz'0, zero_mul] at hmul
          exact hp_ne j₀ hmul.symm
        have hcross_zero : ∀ i ∈ S, ∀ j ∈ S', ∀ x : A, p i * x * p j = 0 := by
          intro i hiS j hjS' x
          by_contra hy_ne
          let y : A := p i * x * p j
          have hy_I : y ∈ I :=
            I.mul_mem_right _ _ (I.mul_mem_right _ _ (Finset.mem_filter.mp hiS).2)
          let a : A := star y * y
          have ha_ne : a ≠ 0 := star_mul_self_ne_zero_cstar hy_ne
          have ha_I : a ∈ I := I.mul_mem_left _ _ hy_I
          have ha_mem_c : a ∈ Subsemigroup.corner (p j) := by
            rw [Subsemigroup.mem_corner_iff (hp j).isIdempotentElem]
            have hyp : y * p j = y := by
              dsimp [y]; simp [mul_assoc, (hp j).isIdempotentElem.eq]
            have hp_sy : p j * star y = star y := by
              calc p j * star y = star (p j) * star y := by rw [(hp j).isSelfAdjoint.star_eq]
                _ = star (y * p j) := (star_mul _ _).symm
                _ = star y := by rw [hyp]
            exact ⟨by dsimp [a]; rw [← mul_assoc, hp_sy],
              by dsimp [a]; rw [mul_assoc, hyp]⟩
          let aC : (hp j).isIdempotentElem.Corner := ⟨a, ha_mem_c⟩
          have haC_ne : aC ≠ 0 := fun h0 ↦ ha_ne (congrArg Subtype.val h0)
          obtain ⟨uC, huC⟩ := hp_div j aC haC_ne
          let invC : (hp j).isIdempotentElem.Corner := (uC⁻¹ : _ˣ)
          have hp_eq : a * invC.1 = p j := by
            have h1 : (aC * invC).1 = p j := by
              have h := congrArg (fun w : (hp j).isIdempotentElem.Corner ↦ w.1) uC.mul_inv
              simpa [invC, huC] using h
            exact h1
          exact (Finset.mem_filter.mp hjS').2 (hp_eq ▸ I.mul_mem_right _ _ ha_I)
        have hcomm : ∀ x : A, z * x = x * z := fun x ↦ by
          have h1 : z * x * z' = 0 := by
            dsimp [z, z']
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_eq_zero fun i hiS ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun j hjS' ↦ hcross_zero i hiS j hjS' x
          have h2 : z' * x * z = 0 := by
            have hst : z * star x * z' = 0 := by
              dsimp [z, z']
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_eq_zero fun i hiS ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun j hjS' ↦ hcross_zero i hiS j hjS' (star x)
            have := congrArg star hst
            simpa [star_mul, mul_assoc, hz_proj.isSelfAdjoint.star_eq,
              hz'_proj.isSelfAdjoint.star_eq] using this
          calc z * x = z * x * 1 := (mul_one _).symm
            _ = z * x * (z + z') := by rw [hsum_zz']
            _ = z * x * z := by rw [mul_add, h1, add_zero]
            _ = (z + z') * x * z := by rw [add_mul, add_mul, h2, add_zero]
            _ = x * z := by rw [hsum_zz', one_mul]
        let _ : CStarAlgebra hz_proj.isIdempotentElem.Corner := cornerCStarAlgebra hz_proj
        let _ : CStarAlgebra hz'_proj.isIdempotentElem.Corner := cornerCStarAlgebra hz'_proj
        have : FiniteDimensional ℂ hz_proj.isIdempotentElem.Corner :=
          (hz_proj.isIdempotentElem.cornerLinearEquivCornerSubmodule
            (R := ℂ)).symm.finiteDimensional
        have : FiniteDimensional ℂ hz'_proj.isIdempotentElem.Corner :=
          (hz'_proj.isIdempotentElem.cornerLinearEquivCornerSubmodule
            (R := ℂ)).symm.finiteDimensional
        have : Nontrivial hz_proj.isIdempotentElem.Corner :=
          ⟨1, 0, fun h ↦ hz_ne (congrArg Subtype.val h)⟩
        have : Nontrivial hz'_proj.isIdempotentElem.Corner :=
          ⟨1, 0, fun h ↦ hz'_ne (congrArg Subtype.val h)⟩
        let ψ := splitCentralStarProjection hz_proj hz'_proj hsum_zz' hzz' hz'z hcomm
        have hfr_sum : Module.finrank ℂ A =
            Module.finrank ℂ hz_proj.isIdempotentElem.Corner +
            Module.finrank ℂ hz'_proj.isIdempotentElem.Corner := by
          rw [LinearEquiv.finrank_eq ψ.toAlgEquiv.toLinearEquiv, Module.finrank_prod]
        have hpos₁ : 0 < Module.finrank ℂ hz_proj.isIdempotentElem.Corner := Module.finrank_pos
        have hpos₂ : 0 < Module.finrank ℂ hz'_proj.isIdempotentElem.Corner := Module.finrank_pos
        obtain ⟨ℓ₁, n₁, hn₁, ⟨φ₁⟩⟩ :=
          ih hz_proj.isIdempotentElem.Corner (by omega)
        obtain ⟨ℓ₂, n₂, hn₂, ⟨φ₂⟩⟩ :=
          ih hz'_proj.isIdempotentElem.Corner (by omega)
        open scoped Matrix.Norms.L2Operator in
        let φ_prod : (hz_proj.isIdempotentElem.Corner × hz'_proj.isIdempotentElem.Corner) ≃⋆ₐ[ℂ]
            ((∀ j : Fin ℓ₁, Matrix (Fin (n₁ j)) (Fin (n₁ j)) ℂ) ×
             (∀ j : Fin ℓ₂, Matrix (Fin (n₂ j)) (Fin (n₂ j)) ℂ)) :=
          { toFun := fun p ↦ (φ₁ p.1, φ₂ p.2)
            invFun := fun q ↦ (φ₁.symm q.1, φ₂.symm q.2)
            left_inv := fun p ↦ by ext <;> simp
            right_inv := fun q ↦ by ext <;> simp
            map_mul' := fun p q ↦ by ext <;> simp
            map_add' := fun p q ↦ by ext <;> simp
            map_smul' := fun c p ↦ by ext <;> simp
            map_star' := fun p ↦ Prod.ext (map_star φ₁ p.1) (map_star φ₂ p.2) }
        have hn_sum : ∀ s : Fin ℓ₁ ⊕ Fin ℓ₂, NeZero (Sum.elim n₁ n₂ s) := fun s ↦
          match s with
          | Sum.inl i => hn₁ i
          | Sum.inr j => hn₂ j
        refine ⟨ℓ₁ + ℓ₂, fun k ↦ Sum.elim n₁ n₂ (finSumFinEquiv.symm k),
          fun k ↦ hn_sum (finSumFinEquiv.symm k),
          ⟨((ψ.trans φ_prod).trans prodSumStarAlgEquiv).trans
            (sumFinStarAlgEquiv (Sum.elim n₁ n₂))⟩⟩

/-- **Isometric Wedderburn–Artin decomposition of finite-dimensional complex $C^*$-algebras**:
every finite-dimensional unital complex $C^*$-algebra `A` is isometrically `ℂ`-`⋆`-isomorphic to
`∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ` (`n j ≥ 1`). -/
theorem exists_isometric_starAlgEquiv_pi_matrix_complex
    {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] :
    ∃ (ℓ : ℕ) (n : Fin ℓ → ℕ) (_ : ∀ j, NeZero (n j)),
      open scoped Matrix.Norms.L2Operator in
        ∃ φ : A ≃⋆ₐ[ℂ] ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ, Isometry φ := by
  obtain ⟨ℓ, n, hn, ⟨φ⟩⟩ :=
    exists_starAlgEquiv_pi_matrix_complex_aux (Module.finrank ℂ A) A le_rfl
  refine ⟨ℓ, n, hn, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  exact ⟨φ, CStarAlgebra.complex_isometry_of_starAlgEquiv_of_finiteDimensional φ⟩

end ComplexSemisimpleWedderburn

/-! ### Section 2: Block-Diagonal Embedding and Maximal Chain Length in `⊕ M_{n_j}(ℂ)` -/

section BlockDiagChains

open scoped Matrix.Norms.L2Operator

/-- Canonical equivalence `(Σ j : Fin ℓ, Fin (n j)) ≃ Fin (∑ j, n j)`. -/
@[expose]
def blockSigmaEquivFin {ℓ : ℕ} (n : Fin ℓ → ℕ) :
    (Σ j : Fin ℓ, Fin (n j)) ≃ Fin (∑ j : Fin ℓ, n j) :=
  Fintype.equivFinOfCardEq (by simp)

/-- `j`-th Euclidean block slice of a vector in `ℂ^N` (`N = ∑ j, n j`). -/
@[expose]
def blockSlice {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ)
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) : EuclideanSpace ℂ (Fin (n j)) :=
  WithLp.toLp 2 fun r ↦ u.ofLp (blockSigmaEquivFin n ⟨j, r⟩)

/-- Coordinate evaluation of `blockSlice j u`. -/
@[simp]
theorem blockSlice_ofLp {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ)
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) (r : Fin (n j)) :
    (blockSlice j u).ofLp r = u.ofLp (blockSigmaEquivFin n ⟨j, r⟩) := rfl

/-- Canonical isometric embedding of the `j`-th block `ℂ^{n_j}` into `ℂ^N`. -/
@[expose]
def blockEmbed {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (n j))) : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j)) :=
  ∑ r : Fin (n j), v.ofLp r • EuclideanSpace.single (blockSigmaEquivFin n ⟨j, r⟩) (1 : ℂ)

/-- `blockEmbed j` commutes with scalar multiplication. -/
@[simp]
theorem blockEmbed_smul {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ) (c : ℂ)
    (v : EuclideanSpace ℂ (Fin (n j))) :
    blockEmbed j (c • v) = c • blockEmbed j v := by
  ext a; simp [blockEmbed, Finset.smul_sum, smul_smul]

/-- `blockEmbed j` maps `0` to `0`. -/
@[simp]
theorem blockEmbed_zero {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ) :
    blockEmbed j (0 : EuclideanSpace ℂ (Fin (n j))) = 0 := by
  ext a; simp [blockEmbed]

/-- Slicing a block-embedded vector at the same index recovers the vector. -/
theorem blockSlice_blockEmbed_eq {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (n j))) :
    blockSlice j (blockEmbed j v) = v := by
  ext r
  simp only [blockSlice, blockEmbed]
  have hval : (∑ s : Fin (n j),
      v.ofLp s • EuclideanSpace.single (blockSigmaEquivFin n ⟨j, s⟩) (1 : ℂ)).ofLp
        (blockSigmaEquivFin n ⟨j, r⟩) =
      ∑ s : Fin (n j),
        (v.ofLp s • EuclideanSpace.single (blockSigmaEquivFin n ⟨j, s⟩) (1 : ℂ)).ofLp
          (blockSigmaEquivFin n ⟨j, r⟩) :=
    let ev : EuclideanSpace ℂ (Fin (∑ l : Fin ℓ, n l)) →+ ℂ :=
      ⟨⟨fun z ↦ z.ofLp (blockSigmaEquivFin n ⟨j, r⟩), rfl⟩, fun _ _ ↦ rfl⟩
    map_sum ev _ _
  rw [hval, Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : blockSigmaEquivFin n ⟨j, r⟩ ≠ blockSigmaEquivFin n ⟨j, s⟩ := fun h ↦
      hsr (eq_of_heq (Sigma.mk.inj_iff.mp ((blockSigmaEquivFin n).injective h)).2).symm
    change v.ofLp s * (Pi.single (blockSigmaEquivFin n ⟨j, s⟩) 1 :
      Fin (∑ l : Fin ℓ, n l) → ℂ) (blockSigmaEquivFin n ⟨j, r⟩) = 0
    simp [Pi.single_eq_of_ne hne]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Slicing a block-embedded vector at a distinct index yields `0`. -/
theorem blockSlice_blockEmbed_ne {ℓ : ℕ} {n : Fin ℓ → ℕ} {j k : Fin ℓ} (hjk : j ≠ k)
    (v : EuclideanSpace ℂ (Fin (n j))) :
    blockSlice k (blockEmbed j v) = 0 := by
  ext r
  simp only [blockSlice, blockEmbed]
  have hval : (∑ s : Fin (n j),
      v.ofLp s • EuclideanSpace.single (blockSigmaEquivFin n ⟨j, s⟩) (1 : ℂ)).ofLp
        (blockSigmaEquivFin n ⟨k, r⟩) =
      ∑ s : Fin (n j),
        (v.ofLp s • EuclideanSpace.single (blockSigmaEquivFin n ⟨j, s⟩) (1 : ℂ)).ofLp
          (blockSigmaEquivFin n ⟨k, r⟩) :=
    let ev : EuclideanSpace ℂ (Fin (∑ l : Fin ℓ, n l)) →+ ℂ :=
      ⟨⟨fun z ↦ z.ofLp (blockSigmaEquivFin n ⟨k, r⟩), rfl⟩, fun _ _ ↦ rfl⟩
    map_sum ev _ _
  rw [hval]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hne : blockSigmaEquivFin n ⟨k, r⟩ ≠ blockSigmaEquivFin n ⟨j, s⟩ := fun h ↦
    hjk (Sigma.mk.inj_iff.mp ((blockSigmaEquivFin n).injective h)).1.symm
  change v.ofLp s * (Pi.single (blockSigmaEquivFin n ⟨j, s⟩) 1 :
    Fin (∑ l : Fin ℓ, n l) → ℂ) (blockSigmaEquivFin n ⟨k, r⟩) = 0
  simp [Pi.single_eq_of_ne hne]

/-- Pythagorean decomposition of `‖u‖²` across the `ℓ` Euclidean block slices. -/
theorem norm_sq_eq_sum_blockSlice {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) :
    ‖u‖ ^ 2 = ∑ j : Fin ℓ, ‖blockSlice j u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp (blockSigmaEquivFin n), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- `blockEmbed j` is isometric. -/
theorem norm_blockEmbed {ℓ : ℕ} {n : Fin ℓ → ℕ} (j : Fin ℓ)
    (v : EuclideanSpace ℂ (Fin (n j))) :
    ‖blockEmbed j v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_sum_blockSlice, Finset.sum_eq_single j]
  · rw [blockSlice_blockEmbed_eq]
  · intro k _ hkj; rw [blockSlice_blockEmbed_ne hkj.symm, norm_zero, zero_pow two_ne_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Every vector in `ℂ^N` equals the sum of its embedded block slices. -/
theorem eq_sum_blockEmbed_blockSlice {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) :
    u = ∑ j : Fin ℓ, blockEmbed j (blockSlice j u) := by
  have hdiff : ‖u - ∑ j : Fin ℓ, blockEmbed j (blockSlice j u)‖ ^ 2 = 0 := by
    rw [norm_sq_eq_sum_blockSlice]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hsl : blockSlice k (u - ∑ j : Fin ℓ, blockEmbed j (blockSlice j u)) = 0 := by
      ext r
      rw [blockSlice_ofLp]
      have hsub : (u - ∑ j : Fin ℓ, blockEmbed j (blockSlice j u)).ofLp
          (blockSigmaEquivFin n ⟨k, r⟩) =
          u.ofLp (blockSigmaEquivFin n ⟨k, r⟩) -
            ∑ j : Fin ℓ, (blockEmbed j (blockSlice j u)).ofLp (blockSigmaEquivFin n ⟨k, r⟩) := by
        let ev : EuclideanSpace ℂ (Fin (∑ l : Fin ℓ, n l)) →+ ℂ :=
          ⟨⟨fun z ↦ z.ofLp (blockSigmaEquivFin n ⟨k, r⟩), rfl⟩, fun _ _ ↦ rfl⟩
        change ev (u - ∑ j : Fin ℓ, blockEmbed j (blockSlice j u)) = _
        rw [map_sub, map_sum]
        rfl
      have hsum_single : ∑ j : Fin ℓ,
          (blockEmbed j (blockSlice j u)).ofLp (blockSigmaEquivFin n ⟨k, r⟩) =
          (blockEmbed k (blockSlice k u)).ofLp (blockSigmaEquivFin n ⟨k, r⟩) :=
        Finset.sum_eq_single k
          (fun j _ hjk ↦ congrArg (fun w : EuclideanSpace ℂ (Fin (n k)) ↦ w.ofLp r)
            (blockSlice_blockEmbed_ne hjk (blockSlice j u)))
          (fun hk ↦ absurd (Finset.mem_univ k) hk)
      rw [hsub, hsum_single]
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin (n k)) ↦ w.ofLp r)
        (blockSlice_blockEmbed_eq k (blockSlice k u))
      change u.ofLp (blockSigmaEquivFin n ⟨k, r⟩) -
        (blockSlice k (blockEmbed k (blockSlice k u))).ofLp r = 0
      rw [h1]; exact sub_self _
    rw [hsl, norm_zero, zero_pow two_ne_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))

/-- Underlying `ℂ`-linear endomorphism of `ℂ^N` acting on the `j`-th block slice via `X j`. -/
@[expose]
def blockDiagLin {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j)) where
  toFun u := WithLp.toLp 2 fun a ↦
    let p := (blockSigmaEquivFin n).symm a
    (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2
  map_add' u v := by
    ext a
    let p := (blockSigmaEquivFin n).symm a
    have hadd : blockSlice p.1 (u + v) = blockSlice p.1 u + blockSlice p.1 v := by ext r; rfl
    change (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 (u + v))).ofLp p.2 =
      (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2 +
      (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 v)).ofLp p.2
    rw [hadd, map_add]; rfl
  map_smul' c u := by
    ext a
    let p := (blockSigmaEquivFin n).symm a
    have hsm : blockSlice p.1 (c • u) = c • blockSlice p.1 u := by ext r; rfl
    change (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 (c • u))).ofLp p.2 =
      c * (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2
    rw [hsm, map_smul]; rfl

/-- Block-diagonal matrix in `M_N(ℂ)` associated to `X ∈ ⊕_{j=1}^ℓ M_{n_j}(ℂ)`. -/
@[expose]
def blockDiagMatrix {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    Matrix (Fin (∑ j : Fin ℓ, n j)) (Fin (∑ j : Fin ℓ, n j)) ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (∑ j : Fin ℓ, n j))).symm
    (blockDiagLin X).toContinuousLinearMap

/-- Action of `blockDiagMatrix X` on `ℂ^N`. -/
theorem toEuclideanLin_blockDiagMatrix {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) :
    Matrix.toEuclideanLin (blockDiagMatrix X) u = blockDiagLin X u := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (∑ j : Fin ℓ, n j))
  change T (blockDiagMatrix X) u = blockDiagLin X u
  simp [T, blockDiagMatrix]

/-- `j`-th block slice of `(blockDiagMatrix X) u` equals `(X j) (blockSlice j u)`. -/
theorem blockSlice_blockDiagMatrix {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) (j : Fin ℓ)
    (u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))) :
    blockSlice j (Matrix.toEuclideanLin (blockDiagMatrix X) u) =
      Matrix.toEuclideanLin (X j) (blockSlice j u) := by
  rw [toEuclideanLin_blockDiagMatrix]
  ext r
  have hp : (blockSigmaEquivFin n).symm (blockSigmaEquivFin n ⟨j, r⟩) = ⟨j, r⟩ :=
    (blockSigmaEquivFin n).symm_apply_apply ⟨j, r⟩
  change (let p := (blockSigmaEquivFin n).symm (blockSigmaEquivFin n ⟨j, r⟩)
    (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2) = _
  dsimp only
  rw [hp]

private theorem blockDiagMatrix_add {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X Y : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    blockDiagMatrix (X + Y) = blockDiagMatrix X + blockDiagMatrix Y := by
  apply Matrix.toEuclideanLin.injective
  ext u a
  rw [map_add Matrix.toEuclideanLin]
  change (Matrix.toEuclideanLin (blockDiagMatrix (X + Y)) u).ofLp a =
    (Matrix.toEuclideanLin (blockDiagMatrix X) u +
      Matrix.toEuclideanLin (blockDiagMatrix Y) u).ofLp a
  rw [toEuclideanLin_blockDiagMatrix, toEuclideanLin_blockDiagMatrix,
    toEuclideanLin_blockDiagMatrix]
  let p := (blockSigmaEquivFin n).symm a
  change (Matrix.toEuclideanLin ((X + Y) p.1) (blockSlice p.1 u)).ofLp p.2 =
    (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2 +
    (Matrix.toEuclideanLin (Y p.1) (blockSlice p.1 u)).ofLp p.2
  simp [map_add]

/-- `blockDiagMatrix` commutes with complex scalar multiplication. -/
theorem blockDiagMatrix_smul {ℓ : ℕ} {n : Fin ℓ → ℕ} (c : ℂ)
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    blockDiagMatrix (c • X) = c • blockDiagMatrix X := by
  apply Matrix.toEuclideanLin.injective
  ext u a
  rw [map_smul Matrix.toEuclideanLin]
  change (Matrix.toEuclideanLin (blockDiagMatrix (c • X)) u).ofLp a =
    (c • Matrix.toEuclideanLin (blockDiagMatrix X) u).ofLp a
  rw [toEuclideanLin_blockDiagMatrix, toEuclideanLin_blockDiagMatrix]
  let p := (blockSigmaEquivFin n).symm a
  change (Matrix.toEuclideanLin (c • X p.1) (blockSlice p.1 u)).ofLp p.2 =
    c * (Matrix.toEuclideanLin (X p.1) (blockSlice p.1 u)).ofLp p.2
  simp [map_smul]

/-- `blockDiagMatrix` is an `ℓ^∞`-to-`ℓ²`-operator linear isometry (`‖blockDiagMatrix X‖ = ‖X‖`). -/
theorem norm_blockDiagMatrix {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    ‖blockDiagMatrix X‖ = ‖X‖ := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun u ↦ ?_
    change ‖Matrix.toEuclideanLin (blockDiagMatrix X) u‖ ≤ ‖X‖ * ‖u‖
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg X) (norm_nonneg u))).1 ?_
    rw [mul_pow, norm_sq_eq_sum_blockSlice, norm_sq_eq_sum_blockSlice, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [blockSlice_blockDiagMatrix]
    have h1 : ‖Matrix.toEuclideanLin (X j) (blockSlice j u)‖ ≤ ‖X j‖ * ‖blockSlice j u‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin (X j)).toContinuousLinearMap.le_opNorm (blockSlice j u)
    have h2 : ‖X j‖ * ‖blockSlice j u‖ ≤ ‖X‖ * ‖blockSlice j u‖ :=
      mul_le_mul_of_nonneg_right (norm_le_pi_norm X j) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2).trans_eq (mul_pow _ _ 2)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change ‖Matrix.toEuclideanLin (X j) v‖ ≤ ‖blockDiagMatrix X‖ * ‖v‖
    have h1 : ‖Matrix.toEuclideanLin (X j) v‖ ≤
        ‖Matrix.toEuclideanLin (blockDiagMatrix X) (blockEmbed j v)‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_eq_sum_blockSlice]
      have hterm : ‖Matrix.toEuclideanLin (X j) v‖ ^ 2 =
          ‖blockSlice j (Matrix.toEuclideanLin (blockDiagMatrix X) (blockEmbed j v))‖ ^ 2 := by
        rw [blockSlice_blockDiagMatrix, blockSlice_blockEmbed_eq]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun k ↦
          ‖blockSlice k (Matrix.toEuclideanLin (blockDiagMatrix X) (blockEmbed j v))‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have h2 : ‖Matrix.toEuclideanLin (blockDiagMatrix X) (blockEmbed j v)‖ ≤
        ‖blockDiagMatrix X‖ * ‖blockEmbed j v‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin (blockDiagMatrix X)).toContinuousLinearMap.le_opNorm
          (blockEmbed j v)
    rw [norm_blockEmbed] at h2
    exact h1.trans h2

private theorem isBirkhoffOrthogonal_blockDiagMatrix_iff {ℓ : ℕ} {n : Fin ℓ → ℕ}
    (X Z : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ) :
    NormedSpace.IsBirkhoffOrthogonal ℂ (blockDiagMatrix X) (blockDiagMatrix Z) ↔
      NormedSpace.IsBirkhoffOrthogonal ℂ X Z := by
  simp only [NormedSpace.isBirkhoffOrthogonal_def]
  refine forall_congr' fun c ↦ ?_
  rw [← blockDiagMatrix_smul, ← blockDiagMatrix_add, norm_blockDiagMatrix, norm_blockDiagMatrix]

/-- For `‖M‖ ≤ 1`, the `1`-isometric subspace `{v | ‖M v‖ = ‖v‖}` equals `normAttainingSubmodule M`
when `‖M‖ = 1` and `⊥` otherwise. -/
@[expose]
def unitIsoSubmodule {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin k)) := by
  classical
  exact if ‖M‖ = 1 then normAttainingSubmodule M else ⊥

/-- When `‖M‖ = 1`, `unitIsoSubmodule M = normAttainingSubmodule M`. -/
theorem unitIsoSubmodule_eq_of_norm_eq_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (h : ‖M‖ = 1) : unitIsoSubmodule M = normAttainingSubmodule M := by
  simp [unitIsoSubmodule, h]

/-- When `‖M‖ ≠ 1`, `unitIsoSubmodule M = ⊥`. -/
theorem unitIsoSubmodule_eq_bot_of_norm_ne_one {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ}
    (h : ‖M‖ ≠ 1) : unitIsoSubmodule M = ⊥ := by
  simp [unitIsoSubmodule, h]

/-- Membership in `unitIsoSubmodule M` (`‖M‖ ≤ 1`) iff `‖M v‖ = ‖v‖`. -/
theorem mem_unitIsoSubmodule_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} (hM : ‖M‖ ≤ 1)
    {v : EuclideanSpace ℂ (Fin k)} :
    v ∈ unitIsoSubmodule M ↔ ‖Matrix.toEuclideanLin M v‖ = ‖v‖ := by
  classical
  dsimp [unitIsoSubmodule]
  split_ifs with h1
  · rw [mem_normAttainingSubmodule_iff, h1, one_mul]
  · rw [Submodule.mem_bot]
    refine ⟨fun hv ↦ by simp [hv], fun hv ↦ ?_⟩
    by_contra hv0
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hlt : ‖M‖ < 1 := lt_of_le_of_ne hM h1
    have hbd : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm v
    rw [hv] at hbd
    nlinarith

/-- Norm-attaining subspace of `blockDiagMatrix X` (`‖X‖ = 1`) decomposes blockwise. -/
theorem mem_normAttainingSubmodule_blockDiag_iff {ℓ : ℕ} {n : Fin ℓ → ℕ}
    {X : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ} (hX : ‖X‖ = 1)
    {u : EuclideanSpace ℂ (Fin (∑ j : Fin ℓ, n j))} :
    u ∈ normAttainingSubmodule (blockDiagMatrix X) ↔
      ∀ j : Fin ℓ, blockSlice j u ∈ unitIsoSubmodule (X j) := by
  rw [mem_normAttainingSubmodule_iff, norm_blockDiagMatrix, hX, one_mul]
  constructor
  · intro hEq j
    rw [mem_unitIsoSubmodule_iff (hX ▸ norm_le_pi_norm X j)]
    have hsq := congrArg (· ^ 2) hEq
    rw [norm_sq_eq_sum_blockSlice, norm_sq_eq_sum_blockSlice] at hsq
    have hle_each : ∀ k : Fin ℓ,
        ‖blockSlice k (Matrix.toEuclideanLin (blockDiagMatrix X) u)‖ ^ 2 ≤
          ‖blockSlice k u‖ ^ 2 := fun k ↦ by
      rw [blockSlice_blockDiagMatrix]
      have h1 : ‖Matrix.toEuclideanLin (X k) (blockSlice k u)‖ ≤ ‖X k‖ * ‖blockSlice k u‖ := by
        simpa [Matrix.l2_opNorm_def] using
          (Matrix.toEuclideanLin (X k)).toContinuousLinearMap.le_opNorm (blockSlice k u)
      have h2 : ‖X k‖ * ‖blockSlice k u‖ ≤ 1 * ‖blockSlice k u‖ :=
        mul_le_mul_of_nonneg_right (hX ▸ norm_le_pi_norm X k) (norm_nonneg _)
      rw [one_mul] at h2
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have hdiff : ∑ k : Fin ℓ,
        (‖blockSlice k u‖ ^ 2 -
          ‖blockSlice k (Matrix.toEuclideanLin (blockDiagMatrix X) u)‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsq, sub_self]
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin ℓ)),
        0 ≤ ‖blockSlice k u‖ ^ 2 -
          ‖blockSlice k (Matrix.toEuclideanLin (blockDiagMatrix X) u)‖ ^ 2 :=
      fun k _ ↦ sub_nonneg.mpr (hle_each k)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j (Finset.mem_univ j)
    rw [blockSlice_blockDiagMatrix] at hj0
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.mp hj0).symm
  · intro hall
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_eq_sum_blockSlice, norm_sq_eq_sum_blockSlice]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockSlice_blockDiagMatrix,
      (mem_unitIsoSubmodule_iff (hX ▸ norm_le_pi_norm X j)).mp (hall j)]

/-- Every matrix `M ∈ M_k(ℂ)` (`k ≥ 1`, `‖M‖ = 1`) attains its norm at a unit vector. -/
theorem exists_unit_normAttaining_vec {k : ℕ} [NeZero k]
    {M : Matrix (Fin k) (Fin k) ℂ} (hM : ‖M‖ = 1) :
    ∃ v : EuclideanSpace ℂ (Fin k), ‖v‖ = 1 ∧ v ∈ normAttainingSet M := by
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin k)) 1) := isCompact_sphere 0 1
  obtain ⟨v, hv_mem, hv_max⟩ := hsphere.exists_isMaxOn
    ⟨EuclideanSpace.single 0 1, by simp⟩
    (Matrix.toEuclideanLin M).toContinuousLinearMap.continuous.norm.continuousOn
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_mem
  refine ⟨v, hv_norm, ?_⟩
  rw [mem_normAttainingSet_iff, hM, hv_norm, mul_one]
  refine le_antisymm ?_ ?_
  · have hle : ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
      simpa [Matrix.l2_opNorm_def] using
        (Matrix.toEuclideanLin M).toContinuousLinearMap.le_opNorm v
    rwa [hM, hv_norm, mul_one] at hle
  · rw [← hM, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖Matrix.toEuclideanLin M x‖ ≤ ‖Matrix.toEuclideanLin M v‖ * ‖x‖
    by_cases hx : x = 0
    · simp [hx]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace ℂ (Fin k) := (‖x‖⁻¹ : ℝ) • x
      have hy : y ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin k)) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hxp.ne']
      have hle : ‖Matrix.toEuclideanLin M y‖ ≤ ‖Matrix.toEuclideanLin M v‖ := hv_max hy
      have hy_eq : y = ((‖x‖⁻¹ : ℝ) : ℂ) • x :=
        PiLp.ext fun r ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) ‖x‖⁻¹ (x.ofLp r)
      have hsc : ‖Matrix.toEuclideanLin M y‖ = ‖x‖⁻¹ * ‖Matrix.toEuclideanLin M x‖ := by
        simp [hy_eq, map_smul, norm_smul]
      rw [hsc] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hxp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm] at hmul

/-- Nonzero scalar multiplication leaves `Γ₀`-out-neighborhoods invariant. -/
theorem spatialOrthoDigraph_outNeighborSet_smul {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {c : 𝕜} (hc : c ≠ 0) (v : E) :
    (NormedSpace.spatialOrthoDigraph 𝕜 E).outNeighborSet (c • v) =
      (NormedSpace.spatialOrthoDigraph 𝕜 E).outNeighborSet v := by
  ext z
  simp [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
    NormedSpace.isBirkhoffOrthogonal_smul_left_iff hc]

private theorem outNeighborSet_blockDiag_subset_iff {ℓ : ℕ} {n : Fin ℓ → ℕ}
    [∀ j, NeZero (n j)] (hℓ : 0 < ℓ)
    {X Y : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℂ
        (∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)).outNeighborSet X ⊆
      (NormedSpace.spatialOrthoDigraph ℂ
        (∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)).outNeighborSet Y ↔
    (NormedSpace.spatialOrthoDigraph ℂ
        (Matrix (Fin (∑ j : Fin ℓ, n j)) (Fin (∑ j : Fin ℓ, n j)) ℂ)).outNeighborSet
          (blockDiagMatrix X) ⊆
      (NormedSpace.spatialOrthoDigraph ℂ
        (Matrix (Fin (∑ j : Fin ℓ, n j)) (Fin (∑ j : Fin ℓ, n j)) ℂ)).outNeighborSet
          (blockDiagMatrix Y) := by
  have hN_pos : 0 < ∑ j : Fin ℓ, n j :=
    Finset.sum_pos (fun j _ ↦ NeZero.pos (n j)) ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  have : NeZero (∑ j : Fin ℓ, n j) := ⟨hN_pos.ne'⟩
  constructor
  · intro hsub
    have hXp : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hYp : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    let X₁ : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ := (‖X‖⁻¹ : ℂ) • X
    let Y₁ : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ := (‖Y‖⁻¹ : ℂ) • Y
    have hX₁_norm : ‖X₁‖ = 1 := by
      simp [X₁, norm_smul, inv_mul_cancel₀ hXp.ne']
    have hY₁_norm : ‖Y₁‖ = 1 := by
      simp [Y₁, norm_smul, inv_mul_cancel₀ hYp.ne']
    have hsub₁ : (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X₁ ⊆
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet Y₁ := by
      have hcX : (‖X‖⁻¹ : ℂ) ≠ 0 := by simp [hXp.ne']
      have hcY : (‖Y‖⁻¹ : ℂ) ≠ 0 := by simp [hYp.ne']
      rwa [spatialOrthoDigraph_outNeighborSet_smul hcX,
        spatialOrthoDigraph_outNeighborSet_smul hcY]
    have hbd_out :
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix X₁) =
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix X) ∧
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix Y₁) =
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix Y) := by
      have hcX : (‖X‖⁻¹ : ℂ) ≠ 0 := by simp [hXp.ne']
      have hcY : (‖Y‖⁻¹ : ℂ) ≠ 0 := by simp [hYp.ne']
      exact ⟨by rw [blockDiagMatrix_smul,
          spatialOrthoDigraph_outNeighborSet_smul hcX],
        by rw [blockDiagMatrix_smul,
          spatialOrthoDigraph_outNeighborSet_smul hcY]⟩
    rw [← hbd_out.1, ← hbd_out.2]
    have hX₁_bd_ne : blockDiagMatrix X₁ ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; rw [norm_blockDiagMatrix, hX₁_norm, norm_zero] at this
      exact one_ne_zero this
    have hY₁_bd_ne : blockDiagMatrix Y₁ ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; rw [norm_blockDiagMatrix, hY₁_norm, norm_zero] at this
      exact one_ne_zero this
    -- Step (a): `‖X₁ j‖ = 1 → ‖Y₁ j‖ = 1`
    have hJ_sub : ∀ j : Fin ℓ, ‖X₁ j‖ = 1 → ‖Y₁ j‖ = 1 := by
      intro j₀ hj₀
      classical
      let Z : ∀ k : Fin ℓ, Matrix (Fin (n k)) (Fin (n k)) ℂ :=
        fun k ↦ if k = j₀ then 0 else Y₁ k
      have hZX : Z ∈ (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X₁ := by
        rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
          NormedSpace.isBirkhoffOrthogonal_def]
        intro c
        calc ‖X₁‖ = 1 := hX₁_norm
          _ = ‖(X₁ + c • Z) j₀‖ := by simp [Z, hj₀]
          _ ≤ ‖X₁ + c • Z‖ := norm_le_pi_norm (X₁ + c • Z) j₀
      have hZY := hsub₁ hZX
      rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        NormedSpace.isBirkhoffOrthogonal_def] at hZY
      have h1 := hZY (-1)
      have hdiff_norm : ‖Y₁ + (-1 : ℂ) • Z‖ ≤ ‖Y₁ j₀‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro k
        rcases eq_or_ne k j₀ with rfl | hk
        · simp [Z]
        · simp [Z, hk]
      exact le_antisymm (hY₁_norm ▸ norm_le_pi_norm Y₁ j₀)
        (by linarith [hY₁_norm])
    -- Step (b): for `‖X₁ j‖ = 1`, `(X₁ j)^⊥ ⊆ (Y₁ j)^⊥` in `M_{n j}(ℂ)`
    have hblock_sub : ∀ j : Fin ℓ, ‖X₁ j‖ = 1 →
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (X₁ j) ⊆
          (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (Y₁ j) := by
      intro j₀ hj₀ W hW
      rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        NormedSpace.isBirkhoffOrthogonal_def] at hW ⊢
      intro μ₀
      rw [hJ_sub j₀ hj₀]
      by_contra hlt
      push Not at hlt
      have hμ₀ : μ₀ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul, add_zero, hJ_sub j₀ hj₀] at hlt; exact lt_irrefl 1 hlt
      classical
      let Z : ∀ k : Fin ℓ, Matrix (Fin (n k)) (Fin (n k)) ℂ :=
        fun k ↦ if h : k = j₀ then h ▸ W else (-μ₀⁻¹) • Y₁ k
      have hZX : Z ∈ (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X₁ := by
        rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
          NormedSpace.isBirkhoffOrthogonal_def]
        intro c
        calc ‖X₁‖ = ‖X₁ j₀‖ := hX₁_norm.trans hj₀.symm
          _ ≤ ‖X₁ j₀ + c • W‖ := hW c
          _ = ‖(X₁ + c • Z) j₀‖ := by simp [Z]
          _ ≤ ‖X₁ + c • Z‖ := norm_le_pi_norm (X₁ + c • Z) j₀
      have hZY := hsub₁ hZX
      rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
        NormedSpace.isBirkhoffOrthogonal_def] at hZY
      have hge := hZY μ₀
      have hle : ‖Y₁ + μ₀ • Z‖ ≤ ‖Y₁ j₀ + μ₀ • W‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro k
        by_cases hk : k = j₀
        · subst hk; simp [Z]
        · have h0 : (Y₁ + μ₀ • Z) k = 0 := by
            simp [Z, hk, smul_smul, mul_inv_cancel₀ hμ₀]
          rw [h0, norm_zero]; exact norm_nonneg _
      linarith [hY₁_norm]
    have hα_ex : ∀ j : Fin ℓ, ‖X₁ j‖ = 1 →
        normAttainingSet (X₁ j) ⊆ normAttainingSet (Y₁ j) ∧
        ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ v ∈ normAttainingSet (X₁ j),
          Matrix.toEuclideanLin (X₁ j) v = α • Matrix.toEuclideanLin (Y₁ j) v := by
      intro j hj
      have hXj_ne : X₁ j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hj; exact zero_ne_one hj
      have hYj := hJ_sub j hj
      have hYj_ne : Y₁ j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hYj; exact zero_ne_one hYj
      obtain ⟨hM_sub, α, _, hprop⟩ :=
        (lemma_3_3_rclike_spatial hXj_ne hYj_ne).mp (hblock_sub j hj)
      obtain ⟨v₀, hv₀_norm, hv₀_att⟩ := exists_unit_normAttaining_vec hj
      have hv₀_Y := hM_sub hv₀_att
      have h1 := mem_normAttainingSet_iff.mp hv₀_att
      have h2 := mem_normAttainingSet_iff.mp hv₀_Y
      rw [hj, hv₀_norm, mul_one, hprop v₀ hv₀_att, norm_smul] at h1
      rw [hYj, hv₀_norm, mul_one] at h2
      rw [h2, mul_one] at h1
      exact ⟨hM_sub, α, h1, hprop⟩
    -- Step (c): proportionality scalars agree across all active blocks `‖X₁ j‖ = 1`
    have hα_agree : ∀ j₁ j₂ : Fin ℓ, ∀ (h₁ : ‖X₁ j₁‖ = 1) (h₂ : ‖X₁ j₂‖ = 1)
        {α₁ α₂ : ℂ}, ‖α₁‖ = 1 → ‖α₂‖ = 1 →
        (∀ v ∈ normAttainingSet (X₁ j₁),
          Matrix.toEuclideanLin (X₁ j₁) v = α₁ • Matrix.toEuclideanLin (Y₁ j₁) v) →
        (∀ v ∈ normAttainingSet (X₁ j₂),
          Matrix.toEuclideanLin (X₁ j₂) v = α₂ • Matrix.toEuclideanLin (Y₁ j₂) v) →
        α₁ = α₂ := by
      intro j₁ j₂ h₁ h₂ α₁ α₂ hα₁ hα₂ hp₁ hp₂
      by_cases hj : j₁ = j₂
      · subst hj
        obtain ⟨v₀, hv₀_norm, hv₀_att⟩ := exists_unit_normAttaining_vec h₁
        have hv₀_Y := (hα_ex j₁ h₁).1 hv₀_att
        have hY_norm : ‖Matrix.toEuclideanLin (Y₁ j₁) v₀‖ = 1 := by
          have := mem_normAttainingSet_iff.mp hv₀_Y
          rwa [hJ_sub j₁ h₁, hv₀_norm, mul_one] at this
        have hEq : (α₁ - α₂) • Matrix.toEuclideanLin (Y₁ j₁) v₀ = 0 := by
          rw [sub_smul, ← hp₁ v₀ hv₀_att, ← hp₂ v₀ hv₀_att, sub_self]
        have h0 := congrArg norm hEq
        rw [norm_smul, hY_norm, mul_one, norm_zero] at h0
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      · by_contra hne_α
        let w : ℂ := (starRingEnd ℂ α₂ - starRingEnd ℂ α₁) / 2
        have ha1w : 1 + α₁ * w = (1 + α₁ * starRingEnd ℂ α₂) / 2 := by
          have h11 : α₁ * starRingEnd ℂ α₁ = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα₁, one_pow, Complex.ofReal_one]
          dsimp [w]; linear_combination -(1 / 2 : ℂ) * h11
        have ha2w : 1 - α₂ * w = (1 + α₂ * starRingEnd ℂ α₁) / 2 := by
          have h22 : α₂ * starRingEnd ℂ α₂ = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα₂, one_pow, Complex.ofReal_one]
          dsimp [w]; linear_combination -(1 / 2 : ℂ) * h22
        have hlt_1 : ‖1 + α₁ * w‖ < 1 := by
          rw [ha1w, norm_div, Complex.norm_ofNat]
          have hpara := parallelogram_law_with_norm ℂ (1 : ℂ) (α₁ * starRingEnd ℂ α₂)
          have hnorm_prod : ‖α₁ * starRingEnd ℂ α₂‖ = 1 := by simp [hα₁, hα₂]
          simp only [norm_one, hnorm_prod] at hpara
          have hne_one : 1 - α₁ * starRingEnd ℂ α₂ ≠ 0 := fun h0 ↦ by
            have heq1 : 1 = α₁ * starRingEnd ℂ α₂ := sub_eq_zero.mp h0
            have hmul := congrArg (· * α₂) heq1
            have h22 : starRingEnd ℂ α₂ * α₂ = 1 := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα₂, one_pow,
                Complex.ofReal_one]
            rw [one_mul, mul_assoc, h22, mul_one] at hmul
            exact hne_α hmul.symm
          have hsub_pos : 0 < ‖1 - α₁ * starRingEnd ℂ α₂‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.mpr hne_one)
          have hsq_lt : ‖1 + α₁ * starRingEnd ℂ α₂‖ ^ 2 < 2 ^ 2 := by linarith
          have hlt2 : ‖1 + α₁ * starRingEnd ℂ α₂‖ < 2 :=
            (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 hsq_lt
          linarith
        have hlt_2 : ‖1 - α₂ * w‖ < 1 := by
          rw [ha2w]
          have hconj : (1 + α₂ * starRingEnd ℂ α₁) / 2 =
              starRingEnd ℂ ((1 + α₁ * starRingEnd ℂ α₂) / 2) := by
            simp [map_div₀, map_add, map_mul, map_ofNat, mul_comm]
          rw [hconj, RCLike.norm_conj, ← ha1w]
          exact hlt_1
        classical
        let Z : ∀ k : Fin ℓ, Matrix (Fin (n k)) (Fin (n k)) ℂ := fun k ↦
          if h : k = j₁ then h ▸ ((α₁ * w) • Y₁ j₁)
          else if h' : k = j₂ then h' ▸ ((-α₂ * w) • Y₁ j₂)
          else -Y₁ k
        obtain ⟨v₁, hv₁_norm, hv₁_att⟩ := exists_unit_normAttaining_vec h₁
        obtain ⟨v₂, hv₂_norm, hv₂_att⟩ := exists_unit_normAttaining_vec h₂
        have hZX : Z ∈ (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet X₁ := by
          rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
            NormedSpace.isBirkhoffOrthogonal_def]
          intro c
          rw [hX₁_norm]
          have hpara := parallelogram_law_with_norm ℂ (1 : ℂ) (c * w)
          simp only [norm_one] at hpara
          have hmax_sq : 1 ≤ ‖1 + c * w‖ ^ 2 ∨ 1 ≤ ‖1 - c * w‖ ^ 2 := by
            by_contra hboth
            push Not at hboth
            linarith [sq_nonneg ‖c * w‖]
          rcases hmax_sq with hge1 | hge2
          · have h1_le : 1 ≤ ‖1 + c * w‖ :=
              (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa using hge1)
            have hv₁_Y := (hα_ex j₁ h₁).1 hv₁_att
            have hY_v₁ : ‖Matrix.toEuclideanLin (Y₁ j₁) v₁‖ = 1 := by
              have := mem_normAttainingSet_iff.mp hv₁_Y
              rwa [hJ_sub j₁ h₁, hv₁_norm, mul_one] at this
            have hact : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₁) v₁‖ = ‖1 + c * w‖ := by
              have hZj₁ : Z j₁ = (α₁ * w) • Y₁ j₁ := by simp [Z]
              change ‖Matrix.toEuclideanLin (X₁ j₁ + c • Z j₁) v₁‖ = _
              rw [hZj₁, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
                map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
                map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, hp₁ v₁ hv₁_att]
              have hcomb : α₁ • Matrix.toEuclideanLin (Y₁ j₁) v₁ +
                  c • ((α₁ * w) • Matrix.toEuclideanLin (Y₁ j₁) v₁) =
                  (α₁ * (1 + c * w)) • Matrix.toEuclideanLin (Y₁ j₁) v₁ := by
                rw [smul_smul, ← add_smul]; congr 1; ring
              rw [hcomb, norm_smul, norm_mul, hα₁, one_mul, hY_v₁, mul_one]
            have hbd : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₁) v₁‖ ≤ ‖(X₁ + c • Z) j₁‖ := by
              have hle : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₁) v₁‖ ≤
                  ‖(X₁ + c • Z) j₁‖ * ‖v₁‖ := by
                simpa [Matrix.l2_opNorm_def] using
                  (Matrix.toEuclideanLin
                    ((X₁ + c • Z) j₁)).toContinuousLinearMap.le_opNorm v₁
              rwa [hv₁_norm, mul_one] at hle
            exact h1_le.trans (hact ▸ hbd.trans (norm_le_pi_norm (X₁ + c • Z) j₁))
          · have h2_le : 1 ≤ ‖1 - c * w‖ :=
              (sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by simpa using hge2)
            have hv₂_Y := (hα_ex j₂ h₂).1 hv₂_att
            have hY_v₂ : ‖Matrix.toEuclideanLin (Y₁ j₂) v₂‖ = 1 := by
              have := mem_normAttainingSet_iff.mp hv₂_Y
              rwa [hJ_sub j₂ h₂, hv₂_norm, mul_one] at this
            have hact : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₂) v₂‖ = ‖1 - c * w‖ := by
              have hZj₂ : Z j₂ = (-α₂ * w) • Y₁ j₂ := by simp [Z, Ne.symm hj]
              change ‖Matrix.toEuclideanLin (X₁ j₂ + c • Z j₂) v₂‖ = _
              rw [hZj₂, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
                map_smul Matrix.toEuclideanLin, LinearMap.smul_apply,
                map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, hp₂ v₂ hv₂_att]
              have hcomb : α₂ • Matrix.toEuclideanLin (Y₁ j₂) v₂ +
                  c • ((-α₂ * w) • Matrix.toEuclideanLin (Y₁ j₂) v₂) =
                  (α₂ * (1 - c * w)) • Matrix.toEuclideanLin (Y₁ j₂) v₂ := by
                rw [smul_smul, ← add_smul]; congr 1; ring
              rw [hcomb, norm_smul, norm_mul, hα₂, one_mul, hY_v₂, mul_one]
            have hbd : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₂) v₂‖ ≤ ‖(X₁ + c • Z) j₂‖ := by
              have hle : ‖Matrix.toEuclideanLin ((X₁ + c • Z) j₂) v₂‖ ≤
                  ‖(X₁ + c • Z) j₂‖ * ‖v₂‖ := by
                simpa [Matrix.l2_opNorm_def] using
                  (Matrix.toEuclideanLin
                    ((X₁ + c • Z) j₂)).toContinuousLinearMap.le_opNorm v₂
              rwa [hv₂_norm, mul_one] at hle
            exact h2_le.trans (hact ▸ hbd.trans (norm_le_pi_norm (X₁ + c • Z) j₂))
        have hZY := hsub₁ hZX
        rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
          NormedSpace.isBirkhoffOrthogonal_def] at hZY
        have hge := hZY 1
        rw [one_smul, hY₁_norm] at hge
        have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
          ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
        obtain ⟨k₀, _, hk₀_max⟩ :=
          Finset.exists_mem_eq_sup' huniv_ne fun k ↦ ‖(Y₁ + Z) k‖
        have hsup_eq : ‖Y₁ + Z‖ = ‖(Y₁ + Z) k₀‖ :=
          le_antisymm
            (by
              rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
              intro k; rw [← hk₀_max]
              exact Finset.le_sup' (fun l ↦ ‖(Y₁ + Z) l‖) (Finset.mem_univ k))
            (norm_le_pi_norm (Y₁ + Z) k₀)
        have hk₀_lt : ‖(Y₁ + Z) k₀‖ < 1 := by
          by_cases hk1 : k₀ = j₁
          · subst hk1
            have : (Y₁ + Z) k₀ = (1 + α₁ * w) • Y₁ k₀ := by
              simp [Z, add_smul, one_smul]
            rw [this, norm_smul, hJ_sub k₀ h₁, mul_one]; exact hlt_1
          · by_cases hk2 : k₀ = j₂
            · subst hk2
              have : (Y₁ + Z) k₀ = (1 - α₂ * w) • Y₁ k₀ := by
                simp [Z, hk1, sub_smul, one_smul, ← sub_eq_add_neg]
              rw [this, norm_smul, hJ_sub k₀ h₂, mul_one]; exact hlt_2
            · have : (Y₁ + Z) k₀ = 0 := by simp [Z, hk1, hk2]
              rw [this, norm_zero]; exact zero_lt_one
        linarith
    -- Pick an active block `j₀` with `‖X₁ j₀‖ = 1`
    have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀_sup⟩ := Finset.exists_mem_eq_sup' huniv_ne fun k ↦ ‖X₁ k‖
    have hj₀_norm : ‖X₁ j₀‖ = 1 := by
      have hsup : ‖X₁‖ = ‖X₁ j₀‖ :=
        le_antisymm
          (by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro k; rw [← hj₀_sup]
            exact Finset.le_sup' (fun l ↦ ‖X₁ l‖) (Finset.mem_univ k))
          (norm_le_pi_norm X₁ j₀)
      exact hsup.symm.trans hX₁_norm
    obtain ⟨_, α₀, hα₀_norm, hα₀_prop⟩ := hα_ex j₀ hj₀_norm
    rw [lemma_3_3_rclike_spatial hX₁_bd_ne hY₁_bd_ne]
    refine ⟨fun u hu ↦ ?_, α₀,
      fun h0 ↦ by rw [h0, norm_zero] at hα₀_norm; exact zero_ne_one hα₀_norm,
      fun u hu ↦ ?_⟩
    · rw [← coe_normAttainingSubmodule] at hu ⊢
      rw [SetLike.mem_coe, mem_normAttainingSubmodule_blockDiag_iff hX₁_norm] at hu
      rw [SetLike.mem_coe, mem_normAttainingSubmodule_blockDiag_iff hY₁_norm]
      intro j
      have huj := hu j
      by_cases hj : ‖X₁ j‖ = 1
      · have hmX : blockSlice j u ∈ normAttainingSubmodule (X₁ j) := by
          simpa [unitIsoSubmodule, hj] using huj
        have hmY : blockSlice j u ∈ normAttainingSubmodule (Y₁ j) := by
          rw [← SetLike.mem_coe, coe_normAttainingSubmodule] at hmX ⊢
          exact (hα_ex j hj).1 hmX
        simpa [unitIsoSubmodule, hJ_sub j hj] using hmY
      · have h0 : blockSlice j u = 0 := by simpa [unitIsoSubmodule, hj] using huj
        rw [h0]; exact (unitIsoSubmodule (Y₁ j)).zero_mem
    · rw [← coe_normAttainingSubmodule, SetLike.mem_coe,
        mem_normAttainingSubmodule_blockDiag_iff hX₁_norm] at hu
      have hslice_eq : ∀ j : Fin ℓ,
          blockSlice j (Matrix.toEuclideanLin (blockDiagMatrix X₁) u) =
            blockSlice j (α₀ • Matrix.toEuclideanLin (blockDiagMatrix Y₁) u) := fun j ↦ by
        have huj := hu j
        by_cases hj : ‖X₁ j‖ = 1
        · obtain ⟨_, αj, hαj_norm, hαj_prop⟩ := hα_ex j hj
          have hα_eq : αj = α₀ :=
            hα_agree j j₀ hj hj₀_norm hαj_norm hα₀_norm hαj_prop hα₀_prop
          have hmX : blockSlice j u ∈ normAttainingSet (X₁ j) := by
            rw [← coe_normAttainingSubmodule, SetLike.mem_coe]
            simpa [unitIsoSubmodule, hj] using huj
          have hsm : blockSlice j (α₀ • Matrix.toEuclideanLin (blockDiagMatrix Y₁) u) =
              α₀ • blockSlice j (Matrix.toEuclideanLin (blockDiagMatrix Y₁) u) := by
            ext r; rfl
          rw [blockSlice_blockDiagMatrix, hsm, blockSlice_blockDiagMatrix, ← hα_eq]
          exact hαj_prop _ hmX
        · have h0 : blockSlice j u = 0 := by simpa [unitIsoSubmodule, hj] using huj
          have hsm : blockSlice j (α₀ • Matrix.toEuclideanLin (blockDiagMatrix Y₁) u) =
              α₀ • blockSlice j (Matrix.toEuclideanLin (blockDiagMatrix Y₁) u) := by
            ext r; rfl
          rw [blockSlice_blockDiagMatrix, hsm, blockSlice_blockDiagMatrix, h0, map_zero,
            map_zero, smul_zero]
      rw [eq_sum_blockEmbed_blockSlice (Matrix.toEuclideanLin (blockDiagMatrix X₁) u),
        eq_sum_blockEmbed_blockSlice (α₀ • Matrix.toEuclideanLin (blockDiagMatrix Y₁) u)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hslice_eq j]
  · intro hsub Z hZ
    rw [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj,
      ← isBirkhoffOrthogonal_blockDiagMatrix_iff] at hZ ⊢
    have hZ_bd : blockDiagMatrix Z ∈
        (NormedSpace.spatialOrthoDigraph ℂ _).outNeighborSet (blockDiagMatrix X) := by
      rwa [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj]
    have hZY_bd := hsub hZ_bd
    rwa [Digraph.mem_outNeighborSet_iff, NormedSpace.spatialOrthoDigraph_adj] at hZY_bd

/-- Strict out-neighborhood inclusion in `⊕ M_{n_j}(ℂ)` coincides with that in `M_N(ℂ)`. -/
theorem outNeighborSet_blockDiag_ssubset_iff {ℓ : ℕ} {n : Fin ℓ → ℕ}
    [∀ j, NeZero (n j)] (hℓ : 0 < ℓ)
    {X Y : ∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    (NormedSpace.spatialOrthoDigraph ℂ
        (∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)).outNeighborSet X ⊂
      (NormedSpace.spatialOrthoDigraph ℂ
        (∀ j : Fin ℓ, Matrix (Fin (n j)) (Fin (n j)) ℂ)).outNeighborSet Y ↔
    (NormedSpace.spatialOrthoDigraph ℂ
        (Matrix (Fin (∑ j : Fin ℓ, n j)) (Fin (∑ j : Fin ℓ, n j)) ℂ)).outNeighborSet
          (blockDiagMatrix X) ⊂
      (NormedSpace.spatialOrthoDigraph ℂ
        (Matrix (Fin (∑ j : Fin ℓ, n j)) (Fin (∑ j : Fin ℓ, n j)) ℂ)).outNeighborSet
          (blockDiagMatrix Y) := by
  rw [Set.ssubset_def, Set.ssubset_def,
    outNeighborSet_blockDiag_subset_iff hℓ hX hY,
    outNeighborSet_blockDiag_subset_iff hℓ hY hX]

end BlockDiagChains

end Papers.arxiv_2407_21582
