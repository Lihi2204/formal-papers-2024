module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.MomentConcentration

/-!
# Full Diagram Classification and Joint Moments (`thm:classification`, `all-moments`)

Proves the two main classification theorems from Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881`, `results-statement.tex`,
`app-classification.tex`):

- `all_diagrams_joint_moments_bound` (`app-classification.tex`, Theorem `all-moments`):
  uniform $O(n^{-1/2})$ convergence of arbitrary constant-order joint moments of all vector and
  scalar diagrams to the joint moments of the asymptotic Gaussian polynomials $Z^\infty$.
- `diagram_classification` (`results-statement.tex`, Theorem `thm:classification`):
  complete classification of scalar trees/forests, vector one-branch trees/trees/forests, and
  joint asymptotic independence.
-/

public section

namespace Papers.arxiv_2404_07881

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory Filter Polynomial

/-! ### Section 3: Uniform Polynomial Joint Moment Bound and Theorem `all-moments` -/

private lemma card_filter_get_eq_count {α : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (L : List α) (x : α) :
    (Finset.univ.filter (fun p : Fin L.length ↦ L.get p = x)).card = L.count x := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.count_cons, Fin.card_filter_univ_succ,
      List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, beq_iff_eq]
    rw [← ih]
    by_cases ha : a = x <;> simp [ha, add_comm]

private lemma rename_ZInfRootedTreePoly {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) (τ : RootedTree) (j : ι₁) :
    MvPolynomial.rename (Sum.map (Prod.map id f) id) (ZInfRootedTreePoly τ j) =
      ZInfRootedTreePoly τ (f j) := by
  classical
  simp only [ZInfRootedTreePoly_eq, map_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
  rfl

private lemma rename_ZInfUnlabeledForestPoly {ι₁ ι₂ : Type*} (f : ι₁ → ι₂)
    (ρ : UnlabeledForest) :
    MvPolynomial.rename (Sum.map (Prod.map id f) id) (ZInfUnlabeledForestPoly ρ) =
      ZInfUnlabeledForestPoly ρ := by
  classical
  simp only [ZInfUnlabeledForestPoly_eq, map_prod]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
  rfl

private lemma rename_ZInfVectorPoly {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) (α : FourierDiagram) (j : ι₁) :
    MvPolynomial.rename (Sum.map (Prod.map id f) id) (ZInfVectorPoly α j) =
      ZInfVectorPoly α (f j) := by
  simp only [ZInfVectorPoly_eq]
  cases reducedTreeForest α with
  | none => simp
  | some p =>
    rw [map_mul, rename_ZInfRootedTreePoly, rename_ZInfUnlabeledForestPoly]

private lemma rename_ZInfScalarPoly {ι₁ ι₂ : Type*} (f : ι₁ → ι₂) (β : ScalarFourierDiagram) :
    MvPolynomial.rename (Sum.map (Prod.map id f) id) (ZInfScalarPoly β) =
      ZInfScalarPoly β := by
  simp only [ZInfScalarPoly_eq]
  cases reducedScalarForest β with
  | none => simp
  | some ρ => exact rename_ZInfUnlabeledForestPoly f ρ

/-- For any fixed abstract polynomial `P_abs` in `(OneBranchTree × Fin k) ⊕ UnlabeledTree`,
evaluating `MvPolynomial.rename (Sum.map (Prod.map id i) id) P_abs` on a Wigner matrix matches its
Gaussian expectation up to `C * n^{-1/2}`, uniformly in `n ≥ 1` and `i : Fin k → Fin n`. -/
theorem evalDiagPoly_rename_expect_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {k : ℕ} (P_abs : MvPolynomial ((OneBranchTree × Fin k) ⊕ UnlabeledTree) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
      let φ : ((OneBranchTree × Fin k) ⊕ UnlabeledTree) →
          ((OneBranchTree × Fin n) ⊕ UnlabeledTree) := Sum.map (Prod.map id i) id
      |∫ ω, evalDiagPoly n (A n ω) (MvPolynomial.rename φ P_abs) ∂P -
        gaussianExpect (MvPolynomial.rename φ P_abs)| ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  -- Prove per monomial `d ∈ P_abs.support` first!
  have hmon : ∀ d : ((OneBranchTree × Fin k) ⊕ UnlabeledTree) →₀ ℕ, ∀ c : ℝ,
      ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
        let φ : ((OneBranchTree × Fin k) ⊕ UnlabeledTree) →
            ((OneBranchTree × Fin n) ⊕ UnlabeledTree) := Sum.map (Prod.map id i) id
        Integrable (fun ω ↦ evalDiagPoly n (A n ω)
            (MvPolynomial.rename φ (MvPolynomial.monomial d c))) P ∧
        |∫ ω, evalDiagPoly n (A n ω)
            (MvPolynomial.rename φ (MvPolynomial.monomial d c)) ∂P -
          gaussianExpect (MvPolynomial.rename φ (MvPolynomial.monomial d c))| ≤
            Cd * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro d c
    -- Decompose `d` into an explicit finite list of vector variables and scalar variables
    let Lv : List (OneBranchTree × Fin k) :=
      d.support.toList.flatMap fun v ↦ match v with
        | Sum.inl p => List.replicate (d v) p
        | Sum.inr _ => []
    let Ls : List UnlabeledTree :=
      d.support.toList.flatMap fun v ↦ match v with
        | Sum.inl _ => []
        | Sum.inr τ => List.replicate (d v) τ
    let q := Lv.length
    let r := Ls.length
    let σf : Fin q → OneBranchTree := fun p ↦ (Lv.get p).1
    let idxf : Fin q → Fin k := fun p ↦ (Lv.get p).2
    let τf : Fin r → UnlabeledTree := fun p ↦ Ls.get p
    let fBσ : OneBranchTree → ℕ := fun σ ↦
      Quotient.liftOn σ.1 VectorDiagram.numNonRoot (fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq)
    let fBτ : UnlabeledTree → ℕ := fun τ ↦
      Quotient.liftOn τ.1 ScalarDiagram.numVerts (fun _ _ ⟨f⟩ ↦ f.numVerts_eq)
    let B : ℕ := max ((Finset.univ : Finset (Fin q)).sup (fun p ↦ fBσ (σf p)))
      ((Finset.univ : Finset (Fin r)).sup (fun p ↦ fBτ (τf p)))
    let C_aut : ℕ := max 1 (max
      ((Finset.univ : Finset (Fin q)).sup (fun p ↦ (σf p).1.autCard))
      ((Finset.univ : Finset (Fin r)).sup (fun p ↦ (τf p).1.autCard)))
    have hBσ : ∀ p : Fin q, fBσ (σf p) ≤ B := fun p ↦
      (Finset.le_sup (f := fun p ↦ fBσ (σf p)) (Finset.mem_univ p)).trans (le_max_left _ _)
    have hBτ : ∀ p : Fin r, fBτ (τf p) ≤ B := fun p ↦
      (Finset.le_sup (f := fun p ↦ fBτ (τf p)) (Finset.mem_univ p)).trans (le_max_right _ _)
    have hgauss_le : ∀ (m : ℕ) (v : ℝ≥0), (v : ℝ) ≤ C_aut →
        0 ≤ ∫ z : ℝ, z ^ m ∂gaussianReal 0 v ∧
        ∫ z : ℝ, z ^ m ∂gaussianReal 0 v ≤ (Nat.factorial m : ℝ) * (C_aut : ℝ) ^ m := by
      intro m v hv
      rcases Nat.even_or_odd' m with ⟨k', rfl | rfl⟩
      · rw [integral_pow_gaussianReal_even]
        refine ⟨by positivity, ?_⟩
        have hdf : (Nat.doubleFactorial (2 * k' - 1) : ℝ) ≤ (Nat.factorial (2 * k') : ℝ) := by
          exact_mod_cast (Nat.doubleFactorial_le_factorial (2 * k' - 1)).trans
            (Nat.factorial_le (Nat.sub_le (2 * k') 1))
        have h1 : (1 : ℝ) ≤ (C_aut : ℝ) := by exact_mod_cast le_max_left 1 _
        have hv_pow : (v : ℝ) ^ k' ≤ (C_aut : ℝ) ^ (2 * k') := by
          calc (v : ℝ) ^ k' ≤ (C_aut : ℝ) ^ k' := pow_le_pow_left₀ v.2 hv _
            _ ≤ (C_aut : ℝ) ^ (2 * k') := pow_le_pow_right₀ h1 (by omega)
        exact mul_le_mul hdf hv_pow (by positivity) (by positivity)
      · rw [integral_pow_gaussianReal_odd]
        exact ⟨le_rfl, by positivity⟩
    let Mg : ℝ := (Nat.factorial (q + r) : ℝ) * (C_aut : ℝ) ^ (q + r)
    let Cd : ℝ := |c| * ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
        (((q + r) * B + 1 : ℕ) : ℝ) * (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
      (Mg ^ (q + r)) * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ))
    have hCd_nn : 0 ≤ Cd := by
      have := wignerMomentBound_nonneg μ μ₀ ((q + r) * B); positivity
    refine ⟨Cd, hCd_nn, fun n hn i ↦ ?_⟩
    let φ : ((OneBranchTree × Fin k) ⊕ UnlabeledTree) →
        ((OneBranchTree × Fin n) ⊕ UnlabeledTree) := Sum.map (Prod.map id i) id
    -- Count of any element in `Lv` and `Ls` matches `d`
    have hcnt_Lv : ∀ p : OneBranchTree × Fin k, Lv.count p = d (Sum.inl p) := by
      intro p
      have hnd : d.support.toList.Nodup := Finset.nodup_toList _
      have hflat : ∀ l : List ((OneBranchTree × Fin k) ⊕ UnlabeledTree), l.Nodup →
          (l.flatMap fun v ↦ match v with
            | Sum.inl x => List.replicate (d v) x
            | Sum.inr _ => []).count p =
          if Sum.inl p ∈ l then d (Sum.inl p) else 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons v tl ih =>
          intro hnd'
          obtain ⟨hv_not, htl_nd⟩ := List.nodup_cons.mp hnd'
          rw [List.flatMap_cons, List.count_append, ih htl_nd]
          cases v with
          | inl x =>
            by_cases hx : x = p
            · subst hx
              simp only [List.count_replicate_self, List.mem_cons, true_or, ↓reduceIte,
                hv_not, add_zero]
            · simp only [List.count_replicate, beq_iff_eq, hx, ↓reduceIte, zero_add,
                List.mem_cons, Sum.inl.injEq]
              by_cases hmem : Sum.inl p ∈ tl <;> simp [hmem, Ne.symm hx]
          | inr τ =>
            simp only [List.count_nil, zero_add, List.mem_cons, reduceCtorEq, false_or]
      have h := hflat d.support.toList hnd
      dsimp only [Lv]
      rw [h]
      simp only [Finset.mem_toList]
      by_cases hmem : Sum.inl p ∈ d.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    have hcnt_Ls : ∀ τ : UnlabeledTree, Ls.count τ = d (Sum.inr τ) := by
      intro τ
      have hnd : d.support.toList.Nodup := Finset.nodup_toList _
      have hflat : ∀ l : List ((OneBranchTree × Fin k) ⊕ UnlabeledTree), l.Nodup →
          (l.flatMap fun v ↦ match v with
            | Sum.inl _ => []
            | Sum.inr x => List.replicate (d v) x).count τ =
          if Sum.inr τ ∈ l then d (Sum.inr τ) else 0 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons v tl ih =>
          intro hnd'
          obtain ⟨hv_not, htl_nd⟩ := List.nodup_cons.mp hnd'
          rw [List.flatMap_cons, List.count_append, ih htl_nd]
          cases v with
          | inl p =>
            simp only [List.count_nil, zero_add, List.mem_cons, reduceCtorEq, false_or]
          | inr x =>
            by_cases hx : x = τ
            · subst hx
              simp only [List.count_replicate_self, List.mem_cons, true_or, ↓reduceIte,
                hv_not, add_zero]
            · simp only [List.count_replicate, beq_iff_eq, hx, ↓reduceIte, zero_add,
                List.mem_cons, Sum.inr.injEq]
              by_cases hmem : Sum.inr τ ∈ tl <;> simp [hmem, Ne.symm hx]
      have h := hflat d.support.toList hnd
      dsimp only [Ls]
      rw [h]
      simp only [Finset.mem_toList]
      by_cases hmem : Sum.inr τ ∈ d.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
    -- Show `evalDiagPoly` on renamed monomial equals `c * (∏ σ_p) * (∏ τ_p)`
    have heval_eq : ∀ A' : Matrix (Fin n) (Fin n) ℝ,
        evalDiagPoly n A' (MvPolynomial.rename φ (MvPolynomial.monomial d c)) =
        c * ((∏ p : Fin q, (σf p).1.evalVector A' (i (idxf p))) *
          (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τf p).1.evalScalar A')) := by
      intro A'
      rw [MvPolynomial.rename_monomial, evalDiagPoly_eq, MvPolynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
      congr 1
      rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      -- Split `d.support` into left and right elements via `Finset.prod_image`
      rw [Finsupp.prod, ← Finset.prod_filter_mul_prod_filter_not d.support (fun v ↦ v.isLeft)]
      have hLv_img : d.support.filter (fun v ↦ v.isLeft) = Lv.toFinset.image Sum.inl := by
        ext v
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, List.mem_toFinset]
        cases v with
        | inl x =>
          simp only [Sum.isLeft_inl, and_true, Sum.inl.injEq, exists_eq_right]
          rw [← List.count_pos_iff, hcnt_Lv x]; omega
        | inr τ => simp
      have hLs_img : d.support.filter (fun v ↦ !v.isLeft) = Ls.toFinset.image Sum.inr := by
        ext v
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, List.mem_toFinset]
        cases v with
        | inl x => simp
        | inr τ =>
          simp only [Sum.isLeft_inr, Bool.not_false, and_true, Sum.inr.injEq, exists_eq_right]
          rw [← List.count_pos_iff, hcnt_Ls τ]; omega
      have hnot_eq : d.support.filter (fun v ↦ ¬(v.isLeft = true)) =
          d.support.filter (fun v ↦ !v.isLeft) := by
        ext v; simp
      rw [hnot_eq, hLv_img, hLs_img,
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      congr 1
      · -- Vector factor
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin q ↦ Lv.get p)
          (fun p _ ↦ List.mem_toFinset.mpr (List.get_mem Lv p))]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        have hcongr : ∏ p ∈ Finset.univ.filter (fun p : Fin q ↦ Lv.get p = x),
            (σf p).1.evalVector A' (i (idxf p)) =
            ∏ _p ∈ Finset.univ.filter (fun p : Fin q ↦ Lv.get p = x),
              x.1.1.evalVector A' (i x.2) :=
          Finset.prod_congr rfl fun p hp ↦ by
            have hEq := (Finset.mem_filter.mp hp).2
            dsimp only [σf, idxf]; rw [hEq]
        rw [hcongr, Finset.prod_const, ← hcnt_Lv x]
        congr 1
        exact (card_filter_get_eq_count Lv x).symm
      · -- Scalar factor
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin r ↦ Ls.get p)
          (fun p _ ↦ List.mem_toFinset.mpr (List.get_mem Ls p))]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        have hcongr : ∏ p ∈ Finset.univ.filter (fun p : Fin r ↦ Ls.get p = τ),
            (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τf p).1.evalScalar A' =
            ∏ _p ∈ Finset.univ.filter (fun p : Fin r ↦ Ls.get p = τ),
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar A' :=
          Finset.prod_congr rfl fun p hp ↦ by
            have hEq := (Finset.mem_filter.mp hp).2
            dsimp only [τf]; rw [hEq]
        rw [hcongr, Finset.prod_const, ← hcnt_Ls τ]
        congr 1
        exact (card_filter_get_eq_count Ls τ).symm
    -- Show `gaussianExpect` on renamed monomial matches the product of Gaussian moments
    have hgauss_eq : gaussianExpect (MvPolynomial.rename φ (MvPolynomial.monomial d c)) =
        c * ((∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
              fun p ↦ (σf p, i (idxf p)) = key).card
                ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
          (∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
              ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)) := by
      rw [MvPolynomial.rename_monomial, gaussianExpect_monomial]
      congr 1
      let d' := Finsupp.mapDomain φ d
      have hd'_inl : ∀ key : OneBranchTree × Fin n,
          d' (Sum.inl key) =
            ((Finset.univ : Finset (Fin q)).filter fun p ↦ (σf p, i (idxf p)) = key).card := by
        intro key
        dsimp only [d']
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        simp_rw [Finsupp.single_apply]
        have hcard_eq : (Finset.univ.filter
            (fun p : Fin q ↦ (σf p, i (idxf p)) = key)).card =
            ∑ x ∈ Lv.toFinset.filter (fun x ↦ (x.1, i x.2) = key), d (Sum.inl x) := by
          have h3 : (Finset.univ.filter fun p : Fin q ↦ (σf p, i (idxf p)) = key).card =
              ∑ x ∈ Lv.toFinset.filter (fun x ↦ (x.1, i x.2) = key),
                (Finset.univ.filter fun p : Fin q ↦ Lv.get p = x).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                List.mem_toFinset]
              exact ⟨fun h ↦ ⟨Lv.get p, ⟨List.get_mem Lv p, h⟩, rfl⟩,
                fun ⟨_, ⟨_, h1⟩, h2⟩ ↦ by dsimp only [σf, idxf]; rw [h2]; exact h1⟩
            · intro x _ y _ hxy
              exact Finset.disjoint_left.mpr fun p hx hy ↦
                hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
          rw [h3]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [card_filter_get_eq_count Lv x, hcnt_Lv x]
        rw [hcard_eq]
        have hfilt : d.support.filter (fun v ↦ φ v = Sum.inl key) =
            (Lv.toFinset.filter (fun x ↦ (x.1, i x.2) = key)).image Sum.inl := by
          ext v
          simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image,
            List.mem_toFinset]
          cases v with
          | inl x =>
            simp only [φ, Sum.map_inl, Sum.inl.injEq, exists_eq_right]
            constructor
            · rintro ⟨hd0, hφ⟩
              exact ⟨(List.count_pos_iff.mp (by rw [hcnt_Lv x]; omega)), hφ⟩
            · rintro ⟨hmem, hφ⟩
              exact ⟨by have := List.count_pos_iff.mpr hmem; rw [hcnt_Lv x] at this; omega, hφ⟩
          | inr τ => simp [φ]
        rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      have hd'_inr : ∀ τ : UnlabeledTree,
          d' (Sum.inr τ) = ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = τ).card := by
        intro τ
        rw [card_filter_get_eq_count Ls τ, hcnt_Ls τ]
        dsimp only [d']
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        simp_rw [Finsupp.single_apply]
        by_cases hmem : Sum.inr τ ∈ d.support
        · rw [Finset.sum_eq_single (Sum.inr τ)]
          · simp [φ]
          · intro v _ hv
            cases v with
            | inl _ => simp [φ]
            | inr u =>
              have hne : u ≠ τ := fun h ↦ hv (congrArg Sum.inr h)
              simp [φ, hne]
          · intro h; exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hmem]
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          cases v with
          | inl x => simp [φ]
          | inr u =>
            have hne : u ≠ τ := fun h ↦ hmem (h ▸ hv)
            simp [φ, hne]
      rw [← Finset.prod_filter_mul_prod_filter_not d'.support (fun v ↦ v.isLeft)]
      have hsupp_L : d'.support.filter (fun v ↦ v.isLeft) =
          ((Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p)))).image Sum.inl := by
        ext v
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ,
          true_and]
        cases v with
        | inl key =>
          simp only [Sum.isLeft_inl, and_true, Sum.inl.injEq, exists_eq_right, hd'_inl key]
          constructor
          · intro hpos
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
            exact ⟨p, (Finset.mem_filter.mp hp).2⟩
          · rintro ⟨p, hp⟩
            exact (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).ne'
        | inr τ => simp
      have hsupp_R : d'.support.filter (fun v ↦ ¬(v.isLeft = true)) =
          ((Finset.univ : Finset (Fin r)).image τf).image Sum.inr := by
        ext v
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ,
          true_and]
        cases v with
        | inl key => simp
        | inr τ =>
          simp only [Sum.isLeft_inr, Bool.false_eq_true, not_false_eq_true, and_true, Sum.inr.injEq,
            exists_eq_right, hd'_inr τ]
          constructor
          · intro hpos
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
            exact ⟨p, (Finset.mem_filter.mp hp).2⟩
          · rintro ⟨p, hp⟩
            exact (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).ne'
      rw [hsupp_L, hsupp_R, Finset.prod_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      congr 1
      · refine Finset.prod_congr rfl fun key _ ↦ ?_
        rw [hd'_inl key]; rfl
      · refine Finset.prod_congr rfl fun τ _ ↦ ?_
        rw [hd'_inr τ]; rfl
    refine ⟨?_, ?_⟩
    · have hfun : (fun ω ↦ evalDiagPoly n (A n ω)
          (MvPolynomial.rename φ (MvPolynomial.monomial d c))) =
          fun ω ↦ c * ((∏ p : Fin q, (σf p).1.evalVector (A n ω) (i (idxf p))) *
            (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τf p).1.evalScalar (A n ω))) := by
        funext ω; exact heval_eq (A n ω)
      rw [hfun]
      exact (integrable_prod_evalVector_evalScalar hn (hA n) σf (fun p ↦ i (idxf p)) τf).const_mul c
    · have hfun : (fun ω ↦ evalDiagPoly n (A n ω)
          (MvPolynomial.rename φ (MvPolynomial.monomial d c))) =
          fun ω ↦ c * ((∏ p : Fin q, (σf p).1.evalVector (A n ω) (i (idxf p))) *
            (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τf p).1.evalScalar (A n ω))) := by
        funext ω; exact heval_eq (A n ω)
      rw [hfun, integral_const_mul, hgauss_eq, ← mul_sub, abs_mul]
      have hjb := joint_moment_oneBranch_unlabeledTree_bound hn (hA n) σf (fun p ↦ i (idxf p)) τf
        hBσ hBτ
      -- Bound the Gaussian moment product inside `hjb` by `Mg ^ (q + r)`
      have hprod_le :
          (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
              ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
                fun p ↦ (σf p, i (idxf p)) = key).card
                  ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
            (∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
              ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
                ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩) ≤ Mg ^ (q + r) := by
        have hMg1 : 1 ≤ Mg := by
          have h1 : (1 : ℝ) ≤ (Nat.factorial (q + r) : ℝ) := by
            exact_mod_cast Nat.factorial_pos (q + r)
          have h2 : (1 : ℝ) ≤ (C_aut : ℝ) ^ (q + r) := by
            have : (1 : ℝ) ≤ (C_aut : ℝ) := by exact_mod_cast le_max_left 1 _
            exact one_le_pow₀ this
          exact one_le_mul_of_one_le_of_one_le h1 h2
        have hL_le : ∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
              fun p ↦ (σf p, i (idxf p)) = key).card
                ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩ ≤ Mg ^ q := by
          have hcard : ((Finset.univ : Finset (Fin q)).image
              (fun p ↦ (σf p, i (idxf p)))).card ≤ q :=
            Finset.card_image_le.trans (by simp)
          calc ∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
                  fun p ↦ (σf p, i (idxf p)) = key).card
                    ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
              ≤ ∏ _key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
                Mg := by
                refine Finset.prod_le_prod₀ (fun key hkey ↦ ?_) (fun key hkey ↦ ?_)
                · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hkey
                  have hv : ((⟨((σf p).1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) : ℝ) ≤ C_aut := by
                    dsimp only
                    exact_mod_cast ((Finset.le_sup (f := fun p ↦ (σf p).1.autCard)
                      (Finset.mem_univ p)).trans (le_max_left _ _)).trans (le_max_right 1 _)
                  exact (hgauss_le _ _ hv).1
                · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hkey
                  have hv : ((⟨((σf p).1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) : ℝ) ≤ C_aut := by
                    dsimp only
                    exact_mod_cast ((Finset.le_sup (f := fun p ↦ (σf p).1.autCard)
                      (Finset.mem_univ p)).trans (le_max_left _ _)).trans (le_max_right 1 _)
                  have hm_le : ((Finset.univ : Finset (Fin q)).filter
                      fun p' ↦ (σf p', i (idxf p')) = (σf p, i (idxf p))).card ≤ q + r :=
                    (Finset.card_filter_le _ _).trans (by simp)
                  have h1 : (1 : ℝ) ≤ (C_aut : ℝ) := by exact_mod_cast le_max_left 1 _
                  exact (hgauss_le _ _ hv).2.trans (mul_le_mul
                    (by exact_mod_cast Nat.factorial_le hm_le)
                    (pow_le_pow_right₀ h1 hm_le) (by positivity) (by positivity))
            _ = Mg ^ ((Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p)))).card :=
                Finset.prod_const Mg
            _ ≤ Mg ^ q := pow_le_pow_right₀ hMg1 hcard
        have hR_le : ∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
              ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩ ≤ Mg ^ r := by
          have hcard : ((Finset.univ : Finset (Fin r)).image τf).card ≤ r :=
            Finset.card_image_le.trans (by simp)
          calc ∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
                  ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩
              ≤ ∏ _v ∈ (Finset.univ : Finset (Fin r)).image τf, Mg := by
                refine Finset.prod_le_prod₀ (fun v hv ↦ ?_) (fun v hv ↦ ?_)
                · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
                  have hv' : ((⟨((τf p).1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) : ℝ) ≤ C_aut := by
                    dsimp only
                    exact_mod_cast ((Finset.le_sup (f := fun p ↦ (τf p).1.autCard)
                      (Finset.mem_univ p)).trans (le_max_right _ _)).trans (le_max_right 1 _)
                  exact (hgauss_le _ _ hv').1
                · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
                  have hv' : ((⟨((τf p).1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) : ℝ) ≤ C_aut := by
                    dsimp only
                    exact_mod_cast ((Finset.le_sup (f := fun p ↦ (τf p).1.autCard)
                      (Finset.mem_univ p)).trans (le_max_right _ _)).trans (le_max_right 1 _)
                  have hm_le : ((Finset.univ : Finset (Fin r)).filter
                      fun p' ↦ τf p' = τf p).card ≤ q + r :=
                    (Finset.card_filter_le _ _).trans (by simp)
                  have h1 : (1 : ℝ) ≤ (C_aut : ℝ) := by exact_mod_cast le_max_left 1 _
                  exact (hgauss_le _ _ hv').2.trans (mul_le_mul
                    (by exact_mod_cast Nat.factorial_le hm_le)
                    (pow_le_pow_right₀ h1 hm_le) (by positivity) (by positivity))
            _ = Mg ^ ((Finset.univ : Finset (Fin r)).image τf).card := Finset.prod_const Mg
            _ ≤ Mg ^ r := pow_le_pow_right₀ hMg1 hcard
        have hR_nn : 0 ≤ ∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
              ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩ := by
          refine Finset.prod_nonneg fun v hv ↦ ?_
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
          have hv' : ((⟨((τf p).1.autCard : ℝ), Nat.cast_nonneg _⟩ : ℝ≥0) : ℝ) ≤ C_aut := by
            dsimp only
            exact_mod_cast ((Finset.le_sup (f := fun p ↦ (τf p).1.autCard)
              (Finset.mem_univ p)).trans (le_max_right _ _)).trans (le_max_right 1 _)
          exact (hgauss_le _ _ hv').1
        rw [pow_add]
        exact mul_le_mul hL_le hR_le hR_nn (by positivity)
      have hjb' :
          |∫ ω, (∏ p : Fin q, (σf p).1.evalVector (A n ω) (i (idxf p))) *
              (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τf p).1.evalScalar (A n ω)) ∂P -
            (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σf p, i (idxf p))),
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
                  fun p ↦ (σf p, i (idxf p)) = key).card
                    ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
              (∏ v ∈ (Finset.univ : Finset (Fin r)).image τf,
                ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τf p = v).card
                  ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)| ≤
          ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
            (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
          (Mg ^ (q + r)) * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ)) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        hjb.trans (mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hprod_le (by positivity)) _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      calc |c| * _
          ≤ |c| * (((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
              (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
            (Mg ^ (q + r)) * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ)) *
              (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hjb' (abs_nonneg c)
        _ = Cd * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp only [Cd]; ring
  -- Sum over `d ∈ P_abs.support`
  choose Cd hCd_nn hCd using fun d : P_abs.support ↦ hmon d.1 (P_abs.coeff d.1)
  refine ⟨∑ d : P_abs.support, Cd d, Finset.sum_nonneg fun d _ ↦ hCd_nn d, fun n hn i ↦ ?_⟩
  intro φ
  have hP_sum : MvPolynomial.rename φ P_abs =
      ∑ d ∈ P_abs.support, MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d)) := by
    conv_lhs => rw [P_abs.as_sum]
    rw [map_sum]
  rw [hP_sum, gaussianExpect_sum]
  have hfun_sum : (fun ω ↦ evalDiagPoly n (A n ω)
      (∑ d ∈ P_abs.support, MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d)))) =
      fun ω ↦ ∑ d ∈ P_abs.support,
        evalDiagPoly n (A n ω) (MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d)))
          := by
    funext ω; rw [evalDiagPoly_eq, map_sum]; rfl
  rw [hfun_sum, integral_finsetSum P_abs.support
    (fun d hd ↦ (hCd ⟨d, hd⟩ n hn i).1), ← Finset.sum_sub_distrib, Finset.sum_mul]
  calc |∑ d ∈ P_abs.support,
          (∫ ω, evalDiagPoly n (A n ω)
              (MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d))) ∂P -
            gaussianExpect (MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d))))|
      ≤ ∑ d ∈ P_abs.support,
          |∫ ω, evalDiagPoly n (A n ω)
              (MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d))) ∂P -
            gaussianExpect (MvPolynomial.rename φ (MvPolynomial.monomial d (P_abs.coeff d)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d : P_abs.support,
          |∫ ω, evalDiagPoly n (A n ω)
              (MvPolynomial.rename φ (MvPolynomial.monomial d.1 (P_abs.coeff d.1))) ∂P -
            gaussianExpect (MvPolynomial.rename φ (MvPolynomial.monomial d.1 (P_abs.coeff d.1)))| :=
        (Finset.sum_coe_sort P_abs.support _).symm
    _ ≤ ∑ d : P_abs.support, Cd d * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun d _ ↦ (hCd d n hn i).2

private lemma prod_sub_prod_telescope {m : ℕ} (f g : Fin m → ℝ) :
    (∏ j : Fin m, f j) - (∏ j : Fin m, g j) =
      ∑ s : Fin m, ∏ j : Fin m, if j < s then f j else if j = s then f j - g j else g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h0 : (∏ j : Fin (m + 1),
        if j < 0 then f j else if j = 0 then f j - g j else g j) =
        (f 0 - g 0) * ∏ j : Fin m, g j.succ := by
      rw [Fin.prod_univ_succ]
      simp only [lt_self_iff_false, Fin.not_lt_zero, Fin.succ_ne_zero, ↓reduceIte]
    have hsucc : ∑ s : Fin m, (∏ j : Fin (m + 1),
        if j < s.succ then f j else if j = s.succ then f j - g j else g j) =
        f 0 * ∑ s : Fin m, ∏ j : Fin m,
          if j < s then f j.succ else if j = s then f j.succ - g j.succ else g j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fin.prod_univ_succ]
      have h0lt : (0 : Fin (m + 1)) < s.succ := Fin.succ_pos s
      simp only [h0lt, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.succ_lt_succ_iff, Fin.succ_inj]
    rw [h0, hsucc, ← ih (fun j ↦ f j.succ) (fun j ↦ g j.succ)]
    ring

/-- **Joint moments of all constant-size diagrams** (`app-classification.tex`, Theorem
`all-moments`): for any Wigner sequence $A = A(n)$ and any constant-size vector diagrams
$\alpha_1, \dots, \alpha_k \in \mathcal{A}$ and scalar diagrams
$\beta_1, \dots, \beta_\ell \in \mathcal{A}_{\mathrm{scalar}}$ (allowing repetitions anywhere),
letting $C_{\mathrm{eff}}(\alpha) = c(\alpha) + c_I(\alpha)$ be the order-1 normalization
exponent (which equals the number of floating components $c(\alpha)$ whenever $c_I(\alpha) = 0$,
in particular for all proper diagrams and all forests),
$$\left|\mathbb{E}\!\left[\prod_{j=1}^k n^{-C_{\mathrm{eff}}(\alpha_j)/2} Z_{\alpha_j, i_j}
  \prod_{r=1}^\ell n^{-C_{\mathrm{eff}}(\beta_r)/2} Z_{\beta_r}\right]
  - \mathbb{E}_\infty\!\left[\prod_{j=1}^k Z^\infty_{\alpha_j, i_j}
    \prod_{r=1}^\ell Z^\infty_{\beta_r}\right]\right| \le C \cdot n^{-1/2},$$
with a constant $C$ independent of $n \ge 1$ and of the root indices $i_1, \dots, i_k \in [n]$. -/
theorem all_diagrams_joint_moments_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {k l : ℕ} (α : Fin k → FourierDiagram) (β : Fin l → ScalarFourierDiagram) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
      |∫ ω,
          (∏ j : Fin k,
            (n : ℝ) ^ (-(((α j).numFloatingComponents +
              (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
              (α j).evalVector (A n ω) (i j)) *
          (∏ r : Fin l,
            (n : ℝ) ^ (-(((β r).numComponents +
              (β r).numIsolatedComponents : ℕ) : ℝ) / 2) *
              (β r).evalScalar (A n ω)) ∂P -
        gaussianExpect
          ((∏ j : Fin k, ZInfVectorPoly (α j) (i j)) *
            (∏ r : Fin l, ZInfScalarPoly (β r)))| ≤
      C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  -- Step 1: Abstract polynomial `P_abs` and uniform polynomial moment bound
  let P_abs : MvPolynomial ((OneBranchTree × Fin k) ⊕ UnlabeledTree) ℝ :=
    (∏ j : Fin k, ZInfVectorPoly (α j) j) * (∏ r : Fin l, ZInfScalarPoly (β r))
  obtain ⟨C_poly, hCpoly_nn, hCpoly⟩ := evalDiagPoly_rename_expect_bound hA P_abs
  -- Step 2: Set up the `m = k + l` factors `X_j` (actual diagrams) and `Y_j` (`evalDiagPoly`)
  let m := k + l
  let eKL : Fin m ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  -- Order-at-most-1 witnesses for each vector and scalar factor (both `X` and `Y`)
  have hX_ordV : ∀ j : Fin k, IsOrderAtMostOneVectorExpr
      (fun n A' idx ↦ (n : ℝ) ^ (-(((α j).numFloatingComponents +
        (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) * (α j).evalVector A' idx) := by
    intro j
    obtain ⟨a, ha⟩ := Quotient.exists_rep (α j)
    change FourierDiagram.mk a = α j at ha
    refine ⟨[(fun n ↦ (n : ℝ) ^ (-(((α j).numFloatingComponents +
      (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2), a)], ?_, fun n _ A' _ idx ↦ ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨(α j).numFloatingComponents + (α j).numFloatingIsolatedComponents,
        ⟨1, zero_le_one, fun n _ ↦ by
          rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
      dsimp only
      have hle := a.classify_full.1
      rw [← ha, FourierDiagram.numFloatingComponents_mk,
        FourierDiagram.numFloatingIsolatedComponents_mk]
      exact hle
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← ha]; rfl
  have hY_ordV : ∀ j : Fin k, IsOrderAtMostOneVectorExpr
      (fun n A' idx ↦ evalDiagPoly n A' (ZInfVectorPoly (α j) idx)) := by
    intro j
    obtain ⟨L₀, hL0, heq0⟩ := hX_ordV j
    obtain ⟨L₁, hL1, heq1⟩ := (vectorDiagram_eqInf_evalDiagPoly (α j)).symm
    refine ⟨L₁ ++ L₀, fun t ht ↦ ?_, fun n hn A' hA' idx ↦ ?_⟩
    · rcases List.mem_append.mp ht with h1 | h0
      · exact (hL1 t h1).to_orderAtMostOne
      · exact hL0 t h0
    · rw [List.map_append, List.sum_append, ← heq1 n hn A' hA' idx, ← heq0 n hn A' hA' idx]; ring
  have hX_ordS : ∀ r : Fin l, IsOrderAtMostOneScalarExpr
      (fun n A' ↦ (n : ℝ) ^ (-(((β r).numComponents +
        (β r).numIsolatedComponents : ℕ) : ℝ) / 2) * (β r).evalScalar A') := by
    intro r
    obtain ⟨b, hb⟩ := Quotient.exists_rep (β r)
    change ScalarFourierDiagram.mk b = β r at hb
    refine ⟨[(fun n ↦ (n : ℝ) ^ (-(((β r).numComponents +
      (β r).numIsolatedComponents : ℕ) : ℝ) / 2), b)], ?_, fun n _ A' _ ↦ ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
      refine ⟨(β r).numComponents + (β r).numIsolatedComponents,
        ⟨1, zero_le_one, fun n _ ↦ by
          rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]⟩, ?_⟩
      dsimp only
      have hle := ScalarDiagram.combExponent_le_components b
      rw [← hb, ScalarFourierDiagram.numComponents_mk,
        ScalarFourierDiagram.numIsolatedComponents_mk]
      exact hle
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← hb]; rfl
  have hY_ordS : ∀ r : Fin l, IsOrderAtMostOneScalarExpr
      (fun n A' ↦ evalDiagPoly n A' (ZInfScalarPoly (β r))) := by
    intro r
    obtain ⟨L₀, hL0, heq0⟩ := hX_ordS r
    obtain ⟨L₁, hL1, heq1⟩ := (scalarDiagram_eqInf_evalDiagPoly (β r)).symm
    refine ⟨L₁ ++ L₀, fun t ht ↦ ?_, fun n hn A' hA' ↦ ?_⟩
    · rcases List.mem_append.mp ht with h1 | h0
      · exact (hL1 t h1).to_orderAtMostOne
      · exact hL0 t h0
    · rw [List.map_append, List.sum_append, ← heq1 n hn A' hA', ← heq0 n hn A' hA']; ring
  -- If `m = 0`, both sides are `1`
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hk0 : k = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hk0; subst hl0
    refine ⟨0, le_rfl, fun n hn i ↦ ?_⟩
    have : IsProbabilityMeasure P := (hA n).1
    have hge1 : gaussianExpect
        (1 : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ) = 1 := by
      simpa using gaussianExpect_C (ι := Fin n) 1
    simp [hge1]
  -- For `m ≥ 1`, let `r_pow := 2 ^ (m - 1)` so `2 * r_pow = 2 ^ m`
  let r_pow : ℕ := 2 ^ (m - 1)
  have hr_pos : 1 ≤ r_pow := Nat.one_le_pow _ _ (by omega)
  have h2r : 2 * r_pow = 2 ^ m := by
    dsimp only [r_pow]; rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  -- Obtain uniform `2^m`-th moment bounds for `X`, `Y`, and `X - Y` on every factor `j : Fin m`
  have hMX : ∀ u : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
      ∫ ω, (match eKL u with
        | Sum.inl j => (n : ℝ) ^ (-(((α j).numFloatingComponents +
            (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            (α j).evalVector (A n ω) (i j)
        | Sum.inr r => (n : ℝ) ^ (-(((β r).numComponents +
            (β r).numIsolatedComponents : ℕ) : ℝ) / 2) *
            (β r).evalScalar (A n ω)) ^ (2 ^ m) ∂P ≤ C := by
    intro u
    cases h : eKL u with
    | inl j =>
      obtain ⟨C, hCnn, hC⟩ := isOrderAtMostOneVectorExpr_even_moment_bound hA (hX_ordV j)
        r_pow hr_pos
      exact ⟨C, hCnn, fun n hn i ↦ by rw [← h2r]; exact hC n hn (i j)⟩
    | inr r =>
      obtain ⟨C, hCnn, hC⟩ := isOrderAtMostOneScalarExpr_even_moment_bound hA (hX_ordS r)
        r_pow hr_pos
      exact ⟨C, hCnn, fun n hn _ ↦ by rw [← h2r]; exact hC n hn⟩
  have hMY : ∀ u : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
      ∫ ω, (match eKL u with
        | Sum.inl j => evalDiagPoly n (A n ω) (ZInfVectorPoly (α j) (i j))
        | Sum.inr r => evalDiagPoly n (A n ω) (ZInfScalarPoly (β r))) ^ (2 ^ m) ∂P ≤ C := by
    intro u
    cases h : eKL u with
    | inl j =>
      obtain ⟨C, hCnn, hC⟩ := isOrderAtMostOneVectorExpr_even_moment_bound hA (hY_ordV j)
        r_pow hr_pos
      exact ⟨C, hCnn, fun n hn i ↦ by rw [← h2r]; exact hC n hn (i j)⟩
    | inr r =>
      obtain ⟨C, hCnn, hC⟩ := isOrderAtMostOneScalarExpr_even_moment_bound hA (hY_ordS r)
        r_pow hr_pos
      exact ⟨C, hCnn, fun n hn _ ↦ by rw [← h2r]; exact hC n hn⟩
  have hMD : ∀ u : Fin m, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin k → Fin n,
      ∫ ω, ((match eKL u with
        | Sum.inl j => (n : ℝ) ^ (-(((α j).numFloatingComponents +
            (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) *
            (α j).evalVector (A n ω) (i j)
        | Sum.inr r => (n : ℝ) ^ (-(((β r).numComponents +
            (β r).numIsolatedComponents : ℕ) : ℝ) / 2) *
            (β r).evalScalar (A n ω)) -
        (match eKL u with
        | Sum.inl j => evalDiagPoly n (A n ω) (ZInfVectorPoly (α j) (i j))
        | Sum.inr r => evalDiagPoly n (A n ω) (ZInfScalarPoly (β r)))) ^ (2 ^ m) ∂P ≤
        C * (n : ℝ) ^ (-(r_pow : ℝ)) := by
    intro u
    cases h : eKL u with
    | inl j =>
      obtain ⟨C, hCnn, hC⟩ := vectorDiagramEqInf_even_moment_bound hA
        (vectorDiagram_eqInf_evalDiagPoly (α j)) r_pow hr_pos
      exact ⟨C, hCnn, fun n hn i ↦ by rw [← h2r]; exact hC n hn (i j)⟩
    | inr r =>
      obtain ⟨C, hCnn, hC⟩ := scalarDiagramEqInf_even_moment_bound hA
        (scalarDiagram_eqInf_evalDiagPoly (β r)) r_pow hr_pos
      exact ⟨C, hCnn, fun n hn _ ↦ by rw [← h2r]; exact hC n hn⟩
  choose CX hCX_nn hCX using hMX
  choose CY hCY_nn hCY using hMY
  choose CD hCD_nn hCD using hMD
  -- Linear combination representations for integrability of arbitrary products of X, Y, X - Y
  have hrep : ∀ (u : Fin m) (n : ℕ) (hn : 1 ≤ n) (i : Fin k → Fin n),
      (∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)), ∀ A' : Matrix (Fin n) (Fin n) ℝ,
        (∀ a b : Fin n, A' a b = A' b a) →
        (match eKL u with
          | Sum.inl j => (n : ℝ) ^ (-(((α j).numFloatingComponents +
              (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) * (α j).evalVector A' (i j)
          | Sum.inr r => (n : ℝ) ^ (-(((β r).numComponents +
              (β r).numIsolatedComponents : ℕ) : ℝ) / 2) * (β r).evalScalar A') =
        (L.map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (a, idx) => a.evalVector A' idx
          | Sum.inr b => b.evalScalar A')).sum) ∧
      (∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)), ∀ A' : Matrix (Fin n) (Fin n) ℝ,
        (∀ a b : Fin n, A' a b = A' b a) →
        (match eKL u with
          | Sum.inl j => evalDiagPoly n A' (ZInfVectorPoly (α j) (i j))
          | Sum.inr r => evalDiagPoly n A' (ZInfScalarPoly (β r))) =
        (L.map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (a, idx) => a.evalVector A' idx
          | Sum.inr b => b.evalScalar A')).sum) := by
    intro u n hn i
    cases h : eKL u with
    | inl j =>
      obtain ⟨Lx, _, hLx⟩ := hX_ordV j
      obtain ⟨Ly, _, hLy⟩ := hY_ordV j
      exact ⟨⟨Lx.map (fun t ↦ (t.1 n, Sum.inl (t.2, i j))), fun A' hA' ↦ by
          have hEq := hLx n hn A' hA' (i j)
          dsimp only at hEq ⊢; rw [hEq, List.map_map]; rfl⟩,
        ⟨Ly.map (fun t ↦ (t.1 n, Sum.inl (t.2, i j))), fun A' hA' ↦ by
          have hEq := hLy n hn A' hA' (i j)
          dsimp only at hEq ⊢; rw [hEq, List.map_map]; rfl⟩⟩
    | inr r =>
      obtain ⟨Lx, _, hLx⟩ := hX_ordS r
      obtain ⟨Ly, _, hLy⟩ := hY_ordS r
      exact ⟨⟨Lx.map (fun t ↦ (t.1 n, Sum.inr t.2)), fun A' hA' ↦ by
          have hEq := hLx n hn A' hA'
          dsimp only at hEq ⊢; rw [hEq, List.map_map]; rfl⟩,
        ⟨Ly.map (fun t ↦ (t.1 n, Sum.inr t.2)), fun A' hA' ↦ by
          have hEq := hLy n hn A' hA'
          dsimp only at hEq ⊢; rw [hEq, List.map_map]; rfl⟩⟩
  let C_tel : ℝ := ∑ s : Fin m,
    ∏ u : Fin m, (if u < s then CX u else if u = s then CD u else CY u) ^ ((1 : ℝ) / (2 ^ m : ℕ))
  have hCtel_nn : 0 ≤ C_tel := Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun u _ ↦ by
    split_ifs <;>
      exact Real.rpow_nonneg (by first | exact hCX_nn u | exact hCD_nn u | exact hCY_nn u) _
  refine ⟨C_tel + C_poly, add_nonneg hCtel_nn hCpoly_nn, fun n hn i ↦ ?_⟩
  have : IsProbabilityMeasure P := (hA n).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let φ : ((OneBranchTree × Fin k) ⊕ UnlabeledTree) →
      ((OneBranchTree × Fin n) ⊕ UnlabeledTree) := Sum.map (Prod.map id i) id
  have hren_P : MvPolynomial.rename φ P_abs =
      (∏ j : Fin k, ZInfVectorPoly (α j) (i j)) * (∏ r : Fin l, ZInfScalarPoly (β r)) := by
    simp only [P_abs, map_mul, map_prod]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ rename_ZInfVectorPoly i (α j) j
    · exact Finset.prod_congr rfl fun r _ ↦ rename_ZInfScalarPoly i (β r)
  let fx (u : Fin m) (ω : Ω) : ℝ := match eKL u with
    | Sum.inl j => (n : ℝ) ^ (-(((α j).numFloatingComponents +
        (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) * (α j).evalVector (A n ω) (i j)
    | Sum.inr r => (n : ℝ) ^ (-(((β r).numComponents +
        (β r).numIsolatedComponents : ℕ) : ℝ) / 2) * (β r).evalScalar (A n ω)
  let fy (u : Fin m) (ω : Ω) : ℝ := match eKL u with
    | Sum.inl j => evalDiagPoly n (A n ω) (ZInfVectorPoly (α j) (i j))
    | Sum.inr r => evalDiagPoly n (A n ω) (ZInfScalarPoly (β r))
  have hfx_prod : ∀ ω, (∏ u : Fin m, fx u ω) =
      (∏ j : Fin k, (n : ℝ) ^ (-(((α j).numFloatingComponents +
        (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) * (α j).evalVector (A n ω) (i j)) *
      (∏ r : Fin l, (n : ℝ) ^ (-(((β r).numComponents +
        (β r).numIsolatedComponents : ℕ) : ℝ) / 2) * (β r).evalScalar (A n ω)) := by
    intro ω
    rw [Fintype.prod_equiv eKL (fun u ↦ fx u ω) (fun x : Fin k ⊕ Fin l ↦ match x with
      | Sum.inl j => (n : ℝ) ^ (-(((α j).numFloatingComponents +
          (α j).numFloatingIsolatedComponents : ℕ) : ℝ) / 2) * (α j).evalVector (A n ω) (i j)
      | Sum.inr r => (n : ℝ) ^ (-(((β r).numComponents +
          (β r).numIsolatedComponents : ℕ) : ℝ) / 2) * (β r).evalScalar (A n ω))
      (fun _ ↦ rfl)]
    exact Fintype.prod_sum_type _
  have hfy_prod : ∀ ω, (∏ u : Fin m, fy u ω) =
      evalDiagPoly n (A n ω) (MvPolynomial.rename φ P_abs) := by
    intro ω
    rw [hren_P, evalDiagPoly_eq, map_mul, map_prod, map_prod,
      Fintype.prod_equiv eKL (fun u ↦ fy u ω) (fun x : Fin k ⊕ Fin l ↦ match x with
        | Sum.inl j => evalDiagPoly n (A n ω) (ZInfVectorPoly (α j) (i j))
        | Sum.inr r => evalDiagPoly n (A n ω) (ZInfScalarPoly (β r)))
        (fun _ ↦ rfl)]
    exact Fintype.prod_sum_type _
  -- Integrability helper for any choice of `(fx u, fy u, fx u - fy u)`
  choose Lx_rep hLx_rep using fun u : Fin m ↦ (hrep u n hn i).1
  choose Ly_rep hLy_rep using fun u : Fin m ↦ (hrep u n hn i).2
  have hint_any : ∀ (p : ℕ) (gs : Fin p → Ω → ℝ),
      (∀ a : Fin p, ∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
        ∀ ω, gs a ω = (L.map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (d, idx) => d.evalVector (A n ω) idx
          | Sum.inr b => b.evalScalar (A n ω))).sum) →
      Integrable (fun ω ↦ ∏ a : Fin p, gs a ω) P := by
    intro p gs hgs
    choose Ls hLs using hgs
    have hfun : (fun ω ↦ ∏ a : Fin p, gs a ω) = fun ω ↦ ∏ a : Fin p,
        ((Ls a).map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (d, idx) => d.evalVector (A n ω) idx
          | Sum.inr b => b.evalScalar (A n ω))).sum := by
      funext ω; exact Finset.prod_congr rfl fun a _ ↦ hLs a ω
    rw [hfun]; exact wigner_integrable_prod_linearComb hn (hA n) Ls
  have hrep_fx : ∀ u : Fin m, ∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
      ∀ ω, fx u ω = (L.map (fun t ↦ t.1 * match t.2 with
        | Sum.inl (d, idx) => d.evalVector (A n ω) idx
        | Sum.inr b => b.evalScalar (A n ω))).sum :=
    fun u ↦ ⟨Lx_rep u, fun ω ↦ hLx_rep u (A n ω) ((hA n).2.2.2.2.2.1 ω)⟩
  have hrep_fy : ∀ u : Fin m, ∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
      ∀ ω, fy u ω = (L.map (fun t ↦ t.1 * match t.2 with
        | Sum.inl (d, idx) => d.evalVector (A n ω) idx
        | Sum.inr b => b.evalScalar (A n ω))).sum :=
    fun u ↦ ⟨Ly_rep u, fun ω ↦ hLy_rep u (A n ω) ((hA n).2.2.2.2.2.1 ω)⟩
  have hrep_diff : ∀ u : Fin m, ∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
      ∀ ω, fx u ω - fy u ω = (L.map (fun t ↦ t.1 * match t.2 with
        | Sum.inl (d, idx) => d.evalVector (A n ω) idx
        | Sum.inr b => b.evalScalar (A n ω))).sum := fun u ↦
    ⟨Lx_rep u ++ (Ly_rep u).map (fun t ↦ (-t.1, t.2)), fun ω ↦ by
      dsimp only [fx, fy]
      rw [hLx_rep u (A n ω) ((hA n).2.2.2.2.2.1 ω), hLy_rep u (A n ω) ((hA n).2.2.2.2.2.1 ω),
        List.map_append, List.sum_append, List.map_map]
      have hneg : ∀ l : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
          (l.map (fun x ↦ (-x.1) * match x.2 with
            | Sum.inl (d, idx) => d.evalVector (A n ω) idx
            | Sum.inr b => b.evalScalar (A n ω))).sum =
          -(l.map (fun x ↦ x.1 * match x.2 with
            | Sum.inl (d, idx) => d.evalVector (A n ω) idx
            | Sum.inr b => b.evalScalar (A n ω))).sum := by
        intro l; induction l with
        | nil => simp
        | cons t tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      change _ = _ + (List.map (fun x ↦ (-x.1) * _) (Ly_rep u)).sum
      rw [hneg]; ring⟩
  -- Bound `|∫ ∏ fx - ∫ ∏ fy| ≤ C_tel * n^{-1/2}` via telescoping + `multilinear_holder_pow_two`
  have htel_bound : |∫ ω, (∏ u : Fin m, fx u ω) ∂P - ∫ ω, (∏ u : Fin m, fy u ω) ∂P| ≤
      C_tel * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_sub (hint_any m fx hrep_fx) (hint_any m fy hrep_fy)]
    have hsub_eq : (fun ω ↦ (∏ u : Fin m, fx u ω) - (∏ u : Fin m, fy u ω)) =
        fun ω ↦ ∑ s : Fin m, ∏ u : Fin m,
          if u < s then fx u ω else if u = s then fx u ω - fy u ω else fy u ω := by
      funext ω; exact prod_sub_prod_telescope (fun u ↦ fx u ω) (fun u ↦ fy u ω)
    have hint_s : ∀ s : Fin m, Integrable (fun ω ↦ ∏ u : Fin m,
        if u < s then fx u ω else if u = s then fx u ω - fy u ω else fy u ω) P := fun s ↦
      hint_any m _ fun u ↦ by
        split_ifs
        · exact hrep_fx u
        · exact hrep_diff u
        · exact hrep_fy u
    rw [hsub_eq, integral_finsetSum Finset.univ (fun s _ ↦ hint_s s), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    let gs (u : Fin m) (ω : Ω) : ℝ :=
      if u < s then fx u ω else if u = s then fx u ω - fy u ω else fy u ω
    have hgs_rep : ∀ u : Fin m, ∃ L : List (ℝ × (VectorDiagram × Fin n ⊕ ScalarDiagram)),
        ∀ ω, gs u ω = (L.map (fun t ↦ t.1 * match t.2 with
          | Sum.inl (d, idx) => d.evalVector (A n ω) idx
          | Sum.inr b => b.evalScalar (A n ω))).sum := fun u ↦ by
      dsimp only [gs]; split_ifs
      · exact hrep_fx u
      · exact hrep_diff u
      · exact hrep_fy u
    have hmh := multilinear_holder_pow_two (P := P) m gs
      (fun u k' _ ↦ by
        have hfun : (fun ω ↦ gs u ω ^ (2 ^ k')) = fun ω ↦ ∏ _a : Fin (2 ^ k'), gs u ω := by
          funext ω; simp
        rw [hfun]; exact hint_any (2 ^ k') (fun _ ↦ gs u) (fun _ ↦ hgs_rep u))
      (fun l' h k' hh _ _ ↦ by
        have hfun : (fun ω ↦ (∏ a : Fin l', h a ω) ^ (2 ^ k')) =
            fun ω ↦ ∏ p : Fin (2 ^ k' * l'),
              h ((finProdFinEquiv.symm p).2) ω := by
          funext ω
          rw [Fintype.prod_equiv finProdFinEquiv.symm (fun p ↦ h (finProdFinEquiv.symm p).2 ω)
            (fun p : Fin (2 ^ k') × Fin l' ↦ h p.2 ω) (fun _ ↦ rfl), Fintype.prod_prod_type]
          simp
        rw [hfun]
        exact hint_any _ _ fun p ↦ by
          obtain ⟨u, hu⟩ := hh (finProdFinEquiv.symm p).2
          rw [hu]; exact hgs_rep u)
    refine hmh.trans ?_
    have hpow_n : ((n : ℝ) ^ (-(r_pow : ℝ))) ^ ((1 : ℝ) / (2 ^ m : ℕ)) =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_mul hn_pos.le]
      congr 1
      have h2r' : (2 : ℝ) * (r_pow : ℝ) = ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h2r
      have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    have hprod_factor :
        (∏ u : Fin m, (if u < s then CX u else if u = s then CD u else CY u) ^
            ((1 : ℝ) / (2 ^ m : ℕ))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        ∏ u : Fin m, (if u < s then CX u ^ ((1 : ℝ) / (2 ^ m : ℕ))
          else if u = s then (CD u * (n : ℝ) ^ (-(r_pow : ℝ))) ^ ((1 : ℝ) / (2 ^ m : ℕ))
          else CY u ^ ((1 : ℝ) / (2 ^ m : ℕ))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
      simp only [lt_self_iff_false, ↓reduceIte]
      rw [Real.mul_rpow (hCD_nn s) (Real.rpow_nonneg hn_pos.le _), hpow_n]
      have hrest : ∏ x ∈ Finset.univ.erase s,
          (if x < s then CX x else if x = s then CD x else CY x) ^ ((1 : ℝ) / (2 ^ m : ℕ)) =
          ∏ x ∈ Finset.univ.erase s,
            (if x < s then CX x ^ ((1 : ℝ) / (2 ^ m : ℕ))
              else if x = s then (CD x * (n : ℝ) ^ (-(r_pow : ℝ))) ^ ((1 : ℝ) / (2 ^ m : ℕ))
              else CY x ^ ((1 : ℝ) / (2 ^ m : ℕ))) :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hne : x ≠ s := (Finset.mem_erase.mp hx).1
          split_ifs <;> rfl
      rw [hrest]; ring
    rw [hprod_factor]
    refine Finset.prod_le_prod₀ (fun u _ ↦ Real.rpow_nonneg (integral_nonneg fun ω ↦
        (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg _) _) (fun u _ ↦ ?_)
    have hnn : 0 ≤ ∫ ω, gs u ω ^ (2 ^ m) ∂P := integral_nonneg fun ω ↦
      (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg _
    dsimp only [gs] at hnn ⊢
    split_ifs at hnn ⊢ with h1 h2
    · exact Real.rpow_le_rpow hnn (hCX u n hn i) (by positivity)
    · exact Real.rpow_le_rpow hnn (hCD u n hn i) (by positivity)
    · exact Real.rpow_le_rpow hnn (hCY u n hn i) (by positivity)
  -- Combine `htel_bound` with `hCpoly` via triangle inequality
  have htri : |∫ ω, (∏ u : Fin m, fx u ω) ∂P -
      gaussianExpect (MvPolynomial.rename φ P_abs)| ≤
      (C_tel + C_poly) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc |∫ ω, (∏ u : Fin m, fx u ω) ∂P - gaussianExpect (MvPolynomial.rename φ P_abs)|
        = |(∫ ω, (∏ u : Fin m, fx u ω) ∂P - ∫ ω, (∏ u : Fin m, fy u ω) ∂P) +
           (∫ ω, (∏ u : Fin m, fy u ω) ∂P - gaussianExpect (MvPolynomial.rename φ P_abs))| := by
          ring_nf
      _ ≤ |∫ ω, (∏ u : Fin m, fx u ω) ∂P - ∫ ω, (∏ u : Fin m, fy u ω) ∂P| +
          |∫ ω, (∏ u : Fin m, fy u ω) ∂P - gaussianExpect (MvPolynomial.rename φ P_abs)| :=
          abs_add_le _ _
      _ ≤ C_tel * (n : ℝ) ^ (-(1 / 2 : ℝ)) + C_poly * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          refine add_le_add htel_bound ?_
          simpa only [hfy_prod] using hCpoly n hn i
      _ = (C_tel + C_poly) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  simpa only [hfx_prod, hren_P] using htri

/-! ### Section 4: Classification Theorem (`thm:classification`) -/

/-- **Classification of constant-size diagrams** (`results-statement.tex`, Theorem
`thm:classification`): summarizes all six parts of the asymptotic classification of scalar and
vector Fourier diagrams under `IsWignerSequence`. -/
theorem diagram_classification
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ μ₀ : Measure ℝ} {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerSequence P μ μ₀ A) :
    -- (1) Scalar trees are asymptotically Gaussian
    (∀ τ : UnlabeledTree,
      TendstoInDistribution (m' := inferInstance)
        (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.evalScalar (A n ω))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (τ.1.autCard : ℝ≥0))) ∧
    -- (2) Scalar forests are asymptotically products of generalized Hermite polynomials
    (∀ ρ : UnlabeledForest,
      ScalarDiagramEqInf
        (fun n M ↦ (n : ℝ) ^ (-(ρ.1.numComponents : ℝ) / 2) * ρ.1.evalScalar M)
        (fun n M ↦ ∏ τ ∈ ρ.components.toFinset,
          (genHermitePoly (ρ.components.count τ) (τ.1.autCard : ℝ)).eval
            ((n : ℝ) ^ (-(1 : ℝ) / 2) * τ.1.evalScalar M))) ∧
    -- (3) One-branch rooted trees are asymptotically Gaussian
    (∀ (σ : OneBranchTree) (i : ∀ n : ℕ, Fin (n + 1)),
      TendstoInDistribution (m' := inferInstance)
        (fun (n : ℕ) ω ↦ σ.1.evalVector (A (n + 1) ω) (i n))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (σ.1.autCard : ℝ≥0))) ∧
    -- (4) Rooted trees are asymptotically products of generalized Hermite polynomials
    (∀ τ : RootedTree,
      VectorDiagramEqInf
        (fun _ M i ↦ τ.1.evalVector M i)
        (fun _ M i ↦ ∏ σ ∈ τ.branches.toFinset,
          (genHermitePoly (τ.branches.count σ) (σ.1.autCard : ℝ)).eval (σ.1.evalVector M i))) ∧
    -- (5) Rooted forests factor asymptotically into floating scalar part times root tree
    (∀ α : RootedForest,
      let c := (RootedForest.floatingPart α).1.numComponents
      VectorDiagramEqInf
        (fun n M i ↦ (n : ℝ) ^ (-(c : ℝ) / 2) * α.1.evalVector M i)
        (fun n M i ↦ ((n : ℝ) ^ (-(c : ℝ) / 2) * (RootedForest.floatingPart α).1.evalScalar M) *
          (RootedForest.rootComponent α).1.evalVector M i)) ∧
    -- (6) Joint asymptotic independence of one-branch rooted trees and rescaled scalar trees
    (∀ (S₀ : Finset OneBranchTree) (T₀ : Finset UnlabeledTree),
      AsymptoticallyIndependent P (fun n ↦ (↥S₀ × Fin n) ⊕ ↥T₀)
        (fun n idx ω ↦ match idx with
          | Sum.inl ⟨σ, i⟩ => σ.1.1.evalVector (A n ω) i
          | Sum.inr τ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * τ.1.1.evalScalar (A n ω))) :=
  ⟨unlabeledTree_tendstoInDistribution_gaussian hA,
   unlabeledForest_eqInf_prod_genHermite,
   oneBranchTree_tendstoInDistribution_gaussian hA,
   rootedTree_eqInf_prod_genHermite,
   rootedForest_eqInf_root_mul_floating,
   oneBranch_unlabeledTree_asymptoticallyIndependent hA⟩

end Papers.arxiv_2404_07881

