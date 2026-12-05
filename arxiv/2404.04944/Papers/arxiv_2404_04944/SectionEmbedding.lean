module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04944.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Section Embedding on $U$-Invariants (`arXiv:2404.04944`)

This module establishes the invariance of lower-left corner minors $D_k(X)$ under conjugation
by upper unitriangular matrices $U = \UT(n)$, shows via column-by-column elimination that every
matrix with nonvanishing corner minors is $U$-conjugate to an anti-lower-triangular matrix in
the section $\Sc$, and uses Zariski density over an infinite field $K$ to extend the restriction
homomorphism $\pi : K[\Hc] \to K[\Sc_{\Hc}]$ to an injective $K$-algebra embedding
$\pi : K(\Hc)^U \hookrightarrow K(\Sc_{\Hc})$.
-/

public section

namespace Papers.arxiv_2404_04944

/-! ### Invariance of corner minors under `U`-conjugation -/

private lemma upperTriangular_mul_submatrix_mRow {R : Type*} [CommRing R] {n : ℕ}
    {U A : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular) (k : Fin n) :
    (U * A).submatrix (mRow k) (nCol k) =
      U.submatrix (mRow k) (mRow k) * A.submatrix (mRow k) (nCol k) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, mRow_apply, nCol_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ k.val ≤ c.val)]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ k.val ≤ c.val),
      U ⟨k.val + a.val, by omega⟩ c * A c ⟨b.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc
    have hlt : c < ⟨k.val + a.val, by omega⟩ := by
      change c.val < k.val + a.val
      omega
    rw [hU hlt, zero_mul]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun c : Fin (n - k.val) ↦ (⟨k.val + c.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro c₁ _ c₂ _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change k.val + c₁.val = k.val + c₂.val at hv
    omega
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨⟨c.val - k.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by dsimp; omega)⟩
  · intro c _
    rfl

private lemma mul_upperTriangular_submatrix_nCol {R : Type*} [CommRing R] {n : ℕ}
    {A U : Matrix (Fin n) (Fin n) R} (hU : U.IsUpperTriangular) (k : Fin n) :
    (A * U).submatrix (mRow k) (nCol k) =
      A.submatrix (mRow k) (nCol k) * U.submatrix (nCol k) (nCol k) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, mRow_apply, nCol_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin n ↦ c.val < n - k.val)]
  have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ ¬ c.val < n - k.val),
      A ⟨k.val + a.val, by omega⟩ c * U c ⟨b.val, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
    have hlt : (⟨b.val, by omega⟩ : Fin n) < c := by
      change b.val < c.val
      omega
    rw [hU hlt, mul_zero]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun c : Fin (n - k.val) ↦ (⟨c.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact c.isLt
  · intro c₁ _ c₂ _ h
    apply Fin.ext
    exact congrArg (Fin.val (n := n)) h
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨⟨c.val, hc⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro c _
    rfl

private lemma strictMono_mRow {n : ℕ} (k : Fin n) : StrictMono (mRow k) := by
  intro a b hab
  simp only [mRow_apply]
  change k.val + a.val < k.val + b.val
  omega

private lemma strictMono_nCol {n : ℕ} (k : Fin n) : StrictMono (nCol k) := by
  intro a b hab
  simp only [nCol_apply]
  exact hab

/-- Lower-left corner minors `D_k(A)` are invariant under conjugation by upper unitriangular
matrices `u ∈ UT(n, R)`. -/
theorem cornerMinor_conj_unitriangular {R : Type*} [CommRing R] {n : ℕ}
    {u : GL (Fin n) R} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) R)
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    cornerMinor ((u⁻¹ : GL (Fin n) R).val * A * (u : GL (Fin n) R).val) k = cornerMinor A k := by
  have hu_uni : (u : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular :=
    (TauCeti.UpperUnitriangularGroup.mem_iff).mp hu
  have huinv_uni : ((u⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).IsUpperUnitriangular :=
    (TauCeti.UpperUnitriangularGroup.mem_iff).mp (inv_mem hu)
  rw [cornerMinor_def, cornerMinor_def,
    mul_upperTriangular_submatrix_nCol hu_uni.isUpperTriangular k,
    upperTriangular_mul_submatrix_mRow huinv_uni.isUpperTriangular k,
    Matrix.det_mul, Matrix.det_mul,
    (huinv_uni.submatrix (strictMono_mRow k)).det_eq_one,
    (hu_uni.submatrix (strictMono_nCol k)).det_eq_one,
    one_mul, mul_one]

/-! ### Unitriangular conjugation into the anti-lower-triangular section -/

private lemma transvectionUnit_mem_unitriangular {K : Type*} [Field K] {n : ℕ}
    {a b : Fin n} (hab : a < b) (c : K) :
    TauCeti.transvectionUnit (ne_of_lt hab) c ∈ UnitriangularGroup K n := by
  rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · have hne : i ≠ j := ne_of_gt hji
    have hneq : ¬ (a = i ∧ b = j) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hab hji
    simp [Matrix.single, hne, hneq]
  · have hneq : ¬ (a = i ∧ b = i) := by rintro ⟨rfl, h⟩; exact ne_of_lt hab h.symm
    simp [Matrix.single, hneq]

private lemma transvection_conj_apply {K : Type*} [Field K] {n : ℕ}
    {a b : Fin n} (hab : a ≠ b) (c : K) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (((TauCeti.transvectionUnit hab c)⁻¹ : GL (Fin n) K).val * A *
      (TauCeti.transvectionUnit hab c : GL (Fin n) K).val) i j =
      A i j - (if i = a then c * A b j else 0) +
        (if j = b then c * A i a else 0) -
        (if i = a ∧ j = b then c * c * A b a else 0) := by
  rw [TauCeti.transvectionUnit_inv, TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  have h1 : (1 + Matrix.single a b (-c)) * A * (1 + Matrix.single a b c) =
      A + Matrix.single a b (-c) * A + A * Matrix.single a b c +
        Matrix.single a b (-c) * A * Matrix.single a b c := by
    noncomm_ring
  rw [h1]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  have hs1 : ∑ x : Fin n, (if a = i ∧ b = x then -c else 0) * A x j =
      if i = a then -(c * A b j) else 0 := by
    by_cases hi : i = a
    · subst hi
      simp
    · simp [Ne.symm hi, hi]
  have hs2 : ∑ x : Fin n, A i x * (if a = x ∧ b = j then c else 0) =
      if j = b then c * A i a else 0 := by
    by_cases hj : j = b
    · subst hj
      simp [mul_comm]
    · simp [Ne.symm hj, hj]
  have hs3 : ∑ x : Fin n, (∑ y : Fin n, (if a = i ∧ b = y then -c else 0) * A y x) *
      (if a = x ∧ b = j then c else 0) =
      if i = a ∧ j = b then -(c * c * A b a) else 0 := by
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, mul_ite, mul_zero, and_true]
      ring
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hax : a = x
      · by_cases hbj : b = j
        · have hai : a ≠ i := fun hai ↦ h ⟨hai.symm, hbj.symm⟩
          simp [hai]
        · simp [hbj]
      · simp [hax]
  rw [hs1, hs2, hs3]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj] <;> ring

private lemma pivot_ne_zero_of_col_zero {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (hD : ∀ k : Fin n, cornerMinor B k ≠ 0)
    (c : Fin n) (hzero : ∀ i j : Fin n, j < c → j < Fin.rev i → B i j = 0) :
    B (Fin.rev c) c ≠ 0 := by
  intro hBc
  have hzero_row : ∀ a : Fin (n - (Fin.rev c).val),
      B.submatrix (mRow (Fin.rev c)) (nCol (Fin.rev c)) ⟨0, by omega⟩ a = 0 := by
    intro a
    simp only [Matrix.submatrix_apply, mRow_apply, nCol_apply, add_zero]
    have ha_le : a.val ≤ c.val := by
      have ha_lt := a.isLt
      simp only [Fin.val_rev] at ha_lt
      omega
    have hrow : (⟨(Fin.rev c).val, (Fin.rev c).isLt⟩ : Fin n) = Fin.rev c := Fin.ext rfl
    rw [hrow]
    rcases lt_or_eq_of_le ha_le with hlt | heq
    · have hcol_lt : (⟨a.val, by omega⟩ : Fin n) < c := hlt
      have hrev_lt : (⟨a.val, by omega⟩ : Fin n) < Fin.rev (Fin.rev c) := by
        rw [Fin.rev_rev]
        exact hcol_lt
      exact hzero (Fin.rev c) ⟨a.val, by omega⟩ hcol_lt hrev_lt
    · have hcol : (⟨a.val, by omega⟩ : Fin n) = c := Fin.ext heq
      rw [hcol]
      exact hBc
  have hdet0 : cornerMinor B (Fin.rev c) = 0 := by
    rw [cornerMinor_def]
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hzero_row
  exact hD (Fin.rev c) hdet0

private lemma exists_clear_rows_in_col {K : Type*} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (hD : ∀ k : Fin n, cornerMinor B k ≠ 0)
    (c : Fin n) (hprev : ∀ i j : Fin n, j < c → j < Fin.rev i → B i j = 0) :
    ∀ t : ℕ, t ≤ (Fin.rev c).val →
      ∃ u ∈ UnitriangularGroup K n,
        (∀ i j : Fin n, j < c → j < Fin.rev i →
          ((u⁻¹ : GL (Fin n) K).val * B * (u : GL (Fin n) K).val) i j = 0) ∧
        (∀ i : Fin n, i.val < t →
          ((u⁻¹ : GL (Fin n) K).val * B * (u : GL (Fin n) K).val) i c = 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨1, one_mem _, ?_, fun i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
    intro i j hj hji
    have h1 : ((1 : GL (Fin n) K)⁻¹ : GL (Fin n) K).val = 1 := by simp
    have h2 : ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := rfl
    rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    exact hprev i j hj hji
  | succ t ih =>
    intro ht
    obtain ⟨u₁, hu₁, hprev₁, hcol₁⟩ := ih (by omega)
    set B₁ : Matrix (Fin n) (Fin n) K :=
      (u₁⁻¹ : GL (Fin n) K).val * B * (u₁ : GL (Fin n) K).val
    have hD₁ : ∀ k : Fin n, cornerMinor B₁ k ≠ 0 := by
      intro k
      rw [cornerMinor_conj_unitriangular hu₁ B k]
      exact hD k
    have hpiv : B₁ (Fin.rev c) c ≠ 0 := pivot_ne_zero_of_col_zero B₁ hD₁ c hprev₁
    set r : Fin n := ⟨t, by omega⟩
    have hr_lt : r < Fin.rev c := by
      change t < (Fin.rev c).val
      omega
    set coeff : K := B₁ r c / B₁ (Fin.rev c) c
    set g : GL (Fin n) K := TauCeti.transvectionUnit (ne_of_lt hr_lt) coeff
    have hg : g ∈ UnitriangularGroup K n := transvectionUnit_mem_unitriangular hr_lt coeff
    have hconj : (((u₁ * g)⁻¹ : GL (Fin n) K).val * B * ((u₁ * g : GL (Fin n) K).val)) =
        (g⁻¹ : GL (Fin n) K).val * B₁ * (g : GL (Fin n) K).val := by
      simp only [B₁, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    refine ⟨u₁ * g, mul_mem hu₁ hg, ?_, ?_⟩
    · intro i j hj hji
      rw [hconj, transvection_conj_apply]
      have hB₁_ij : B₁ i j = 0 := hprev₁ i j hj hji
      have hB₁_bj : B₁ (Fin.rev c) j = 0 := by
        apply hprev₁ (Fin.rev c) j hj
        rw [Fin.rev_rev]
        exact hj
      have h3 : (if j = Fin.rev c then coeff * B₁ i r else 0) = 0 := by
        split_ifs with hjb
        · subst hjb
          have hr_c : r < c := lt_trans hr_lt hj
          have hr_revi : r < Fin.rev i := lt_trans hr_lt hji
          rw [hprev₁ i r hr_c hr_revi, mul_zero]
        · rfl
      have h4 : (if i = r ∧ j = Fin.rev c then coeff * coeff * B₁ (Fin.rev c) r else 0) = 0 := by
        split_ifs with h
        · rcases h with ⟨_, hjb⟩
          subst hjb
          have hr_c : r < c := lt_trans hr_lt hj
          have hr_rev : r < Fin.rev (Fin.rev c) := by
            rw [Fin.rev_rev]
            exact hr_c
          rw [hprev₁ (Fin.rev c) r hr_c hr_rev, mul_zero]
        · rfl
      rw [hB₁_ij, hB₁_bj, mul_zero, ite_self, sub_zero, h3, add_zero, h4, sub_zero]
    · intro i hi
      rw [hconj, transvection_conj_apply]
      have hi_lt : i < Fin.rev c := by
        change i.val < (Fin.rev c).val
        omega
      have hc_lt_revi : c < Fin.rev i := by
        have hv1 := Fin.val_rev c
        have hv2 := Fin.val_rev i
        change c.val < (Fin.rev i).val
        omega
      have h3 : (if c = Fin.rev c then coeff * B₁ i r else 0) = 0 := by
        split_ifs with hcb
        · have hr_c : r < c := hcb ▸ hr_lt
          have hr_revi : r < Fin.rev i := lt_trans hr_c hc_lt_revi
          rw [hprev₁ i r hr_c hr_revi, mul_zero]
        · rfl
      have h4 : (if i = r ∧ c = Fin.rev c then coeff * coeff * B₁ (Fin.rev c) r else 0) = 0 := by
        split_ifs with h
        · rcases h with ⟨_, hcb⟩
          have hr_c : r < c := hcb ▸ hr_lt
          have hr_rev : r < Fin.rev (Fin.rev c) := by
            rw [Fin.rev_rev]
            exact hr_c
          rw [hprev₁ (Fin.rev c) r hr_c hr_rev, mul_zero]
        · rfl
      rw [h3, add_zero, h4, sub_zero]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, coeff]
        rw [div_mul_cancel₀ _ hpiv, sub_self]
      · simp only [hir, ↓reduceIte, sub_zero]
        have hi_t : i.val < t := by
          have hne : i.val ≠ t := fun h ↦ hir (Fin.ext h)
          omega
        exact hcol₁ i hi_t

private lemma exists_clear_cols {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hD : ∀ k : Fin n, cornerMinor A k ≠ 0) :
    ∀ s : ℕ, s ≤ n →
      ∃ u ∈ UnitriangularGroup K n,
        ∀ i j : Fin n, j.val < s → j < Fin.rev i →
          ((u⁻¹ : GL (Fin n) K).val * A * (u : GL (Fin n) K).val) i j = 0 := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨1, one_mem _, fun _ j hj ↦ (Nat.not_lt_zero j.val hj).elim⟩
  | succ s ih =>
    intro hs
    obtain ⟨u₁, hu₁, hprev₁⟩ := ih (by omega)
    set B₁ : Matrix (Fin n) (Fin n) K :=
      (u₁⁻¹ : GL (Fin n) K).val * A * (u₁ : GL (Fin n) K).val
    have hD₁ : ∀ k : Fin n, cornerMinor B₁ k ≠ 0 := by
      intro k
      rw [cornerMinor_conj_unitriangular hu₁ A k]
      exact hD k
    set c : Fin n := ⟨s, by omega⟩
    have hprev_c : ∀ i j : Fin n, j < c → j < Fin.rev i → B₁ i j = 0 := fun i j hj hji ↦
      hprev₁ i j hj hji
    obtain ⟨u₂, hu₂, hprev₂, hcol₂⟩ :=
      exists_clear_rows_in_col B₁ hD₁ c hprev_c (Fin.rev c).val le_rfl
    refine ⟨u₁ * u₂, mul_mem hu₁ hu₂, ?_⟩
    intro i j hj hji
    have hconj : (((u₁ * u₂)⁻¹ : GL (Fin n) K).val * A * ((u₁ * u₂ : GL (Fin n) K).val)) =
        (u₂⁻¹ : GL (Fin n) K).val * B₁ * (u₂ : GL (Fin n) K).val := by
      simp only [B₁, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    rw [hconj]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj_lt | hj_eq
    · exact hprev₂ i j hj_lt hji
    · have hjc : j = c := Fin.ext hj_eq
      subst hjc
      have hi_lt : i.val < (Fin.rev c).val := by
        have hv1 := Fin.val_rev c
        have hv2 := Fin.val_rev i
        change c.val < (Fin.rev i).val at hji
        omega
      exact hcol₂ i hi_lt

/-- Every matrix `A` over a field `K` with all lower-left corner minors nonzero is
`U`-conjugate to an anti-lower-triangular matrix (vanishing strictly above the anti-diagonal). -/
theorem exists_unitriangular_conj_in_section {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hD : ∀ k : Fin n, cornerMinor A k ≠ 0) :
    ∃ u ∈ UnitriangularGroup K n,
      ∀ i j : Fin n, j < Fin.rev i →
        ((u⁻¹ : GL (Fin n) K).val * A * (u : GL (Fin n) K).val) i j = 0 := by
  obtain ⟨u, hu, hzero⟩ := exists_clear_cols A hD n le_rfl
  exact ⟨u, hu, fun i j hji ↦ hzero i j j.isLt hji⟩

/-! ### Nonvanishing of the product of corner minors -/

private def antiDiagMatrix (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ if Fin.rev i = j then 1 else 0

private lemma cornerMinor_antiDiagMatrix_ne_zero (K : Type*) [Field K] {n : ℕ} (k : Fin n) :
    cornerMinor (antiDiagMatrix K n) k ≠ 0 := by
  rw [cornerMinor_def]
  have hsub : (antiDiagMatrix K n).submatrix (mRow k) (nCol k) =
      (1 : Matrix (Fin (n - k.val)) (Fin (n - k.val)) K).submatrix Fin.revPerm id := by
    ext a b
    simp only [Matrix.submatrix_apply, antiDiagMatrix, Matrix.of_apply, mRow_apply, nCol_apply,
      Matrix.one_apply, id_eq, Fin.revPerm_apply]
    have hiff : (Fin.rev (⟨k.val + a.val, by omega⟩ : Fin n) = ⟨b.val, by omega⟩) ↔
        Fin.rev a = b := by
      constructor
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_rev] at hv ⊢
        omega
      · intro h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_rev] at hv ⊢
        omega
    simp [hiff]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n - k.val))) with h | h <;>
    simp [h]

/-- The product of the lower-left corner minors `∏ k, D_k(X_0)` is a nonzero polynomial in
`K[Mat(n)^⊕m]` whenever `0 < m`. -/
theorem prod_cornerMinor_ne_zero (K : Type*) [Field K] {m n : ℕ} (hm : 0 < m) :
    (∏ k : Fin n, cornerMinor (genericMatrix K m n ⟨0, hm⟩) k) ≠ 0 := by
  intro hzero
  let x₀ : Fin m × Fin n × Fin n → K := fun p ↦ antiDiagMatrix K n p.2.1 p.2.2
  have heval := congrArg (MvPolynomial.eval x₀) hzero
  rw [map_zero, map_prod] at heval
  have hne : (∏ k : Fin n, MvPolynomial.eval x₀ (cornerMinor (genericMatrix K m n ⟨0, hm⟩) k)) ≠
      0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    rw [ringHom_map_cornerMinor]
    have hmap : (genericMatrix K m n ⟨0, hm⟩).map (MvPolynomial.eval x₀) = antiDiagMatrix K n := by
      ext i j
      simp [x₀]
    rw [hmap]
    exact cornerMinor_antiDiagMatrix_ne_zero K k
  exact hne heval

/-! ### Restriction embedding `π : K(Mat(n)^⊕m)^U ↪ K(S_H)` -/

private lemma eval_rhoAlgHom (K : Type*) [Field K] (m n : ℕ) (g : GL (Fin n) K)
    (M : Fin m → Matrix (Fin n) (Fin n) K) (f : MatPoly K m n) :
    MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2)
        (rhoAlgHom K m n g f) =
      MvPolynomial.eval
        (fun p : Fin m × Fin n × Fin n ↦
          ((g⁻¹ : GL (Fin n) K).val * M p.1 * (g : GL (Fin n) K).val) p.2.1 p.2.2) f := by
  let ev₁ : MatPoly K m n →ₐ[K] K :=
    MvPolynomial.aeval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2)
  let ev₂ : MatPoly K m n →ₐ[K] K :=
    MvPolynomial.aeval (fun p : Fin m × Fin n × Fin n ↦
      ((g⁻¹ : GL (Fin n) K).val * M p.1 * (g : GL (Fin n) K).val) p.2.1 p.2.2)
  change (ev₁.comp (rhoAlgHom K m n g)) f = ev₂ f
  refine DFunLike.congr_fun ?_ f
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i, j⟩
  rw [AlgHom.comp_apply, rhoAlgHom_X]
  simp only [ev₂, MvPolynomial.aeval_X]
  have hmat : ev₁.mapMatrix (conjGenericMatrix K m n g l) =
      (g⁻¹ : GL (Fin n) K).val * M l * (g : GL (Fin n) K).val := by
    rw [conjGenericMatrix_def, map_mul, map_mul]
    have hconst : ∀ A : Matrix (Fin n) (Fin n) K,
        ev₁.mapMatrix (A.map (algebraMap K (MatPoly K m n))) = A := by
      intro A
      ext a b
      simp [ev₁]
    have hgen : ev₁.mapMatrix (genericMatrix K m n l) = M l := by
      ext a b
      simp [ev₁]
    rw [hconst, hconst, hgen]
  exact congrFun (congrFun hmat i) j

private lemma eval_piSectionAlgHom_of_in_section (K : Type*) [Field K] {m n : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) K)
    (hsec : ∀ (l : Fin m) (i j : Fin n), l.val = 0 → j < Fin.rev i → M l i j = 0)
    (f : MatPoly K m n) :
    MvPolynomial.eval (fun p : TupleSectionIdx m n ↦ M p.1.1 p.1.2.1 p.1.2.2)
        (piSectionAlgHom K m n f) =
      MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2) f := by
  let evS : TupleSectionPoly K m n →ₐ[K] K :=
    MvPolynomial.aeval (fun p : TupleSectionIdx m n ↦ M p.1.1 p.1.2.1 p.1.2.2)
  let evM : MatPoly K m n →ₐ[K] K :=
    MvPolynomial.aeval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2)
  change (evS.comp (piSectionAlgHom K m n)) f = evM f
  refine DFunLike.congr_fun ?_ f
  apply MvPolynomial.algHom_ext
  rintro ⟨l, i, j⟩
  rw [AlgHom.comp_apply, piSectionAlgHom_X]
  split_ifs with h
  · simp [evS, evM]
  · simp only [map_zero, evM, MvPolynomial.aeval_X]
    push Not at h
    exact (hsec l i j h.1 h.2).symm

private lemma dvd_of_isRelPrime_dvd_mul {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] {a b c : R} (hrel : IsRelPrime a b) (hdvd : a ∣ b * c) :
    a ∣ c := by
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  have hunit : IsUnit (gcd a b) := gcd_isUnit_iff_isRelPrime.mpr hrel
  have hdvd_gcd : a ∣ gcd (a * c) (b * c) := dvd_gcd (dvd_mul_right a c) hdvd
  have hassoc : Associated (gcd (a * c) (b * c)) (gcd a b * c) := gcd_mul_right' c a b
  have hdvd_mul : a ∣ gcd a b * c := dvd_trans hdvd_gcd hassoc.dvd
  exact (Associated.dvd_iff_dvd_right (associated_unit_mul_left c _ hunit)).mp hdvd_mul

private lemma rhoAlgEquiv_dvd_of_mem_uInvariantField {K : Type*} [Field K] {m n : ℕ}
    {p q : MatPoly K m n} (hq : q ≠ 0) (hrel : IsRelPrime p q)
    (hf : toMatRat K m n p / toMatRat K m n q ∈ uInvariantField K m n)
    {u : GL (Fin n) K} (hu : u ∈ UnitriangularGroup K n) :
    rhoAlgEquiv K m n u q ∣ q := by
  have hinv_mem : u⁻¹ ∈ UnitriangularGroup K n := inv_mem hu
  have hfix : ratRhoAlgEquiv K m n u⁻¹ (toMatRat K m n p / toMatRat K m n q) =
      toMatRat K m n p / toMatRat K m n q :=
    (mem_uInvariantField K m n _).mp hf u⁻¹ hinv_mem
  rw [map_div₀, ratRhoAlgEquiv_toMatRat, ratRhoAlgEquiv_toMatRat] at hfix
  have hq0 : toMatRat K m n q ≠ 0 := by
    intro h
    exact hq (toMatRat_injective K m n (by rw [h, map_zero]))
  have hqu0 : toMatRat K m n (rhoAlgEquiv K m n u⁻¹ q) ≠ 0 := by
    intro h
    have h0 : rhoAlgEquiv K m n u⁻¹ q = 0 :=
      toMatRat_injective K m n (by rw [h, map_zero])
    exact hq ((rhoAlgEquiv K m n u⁻¹).injective (by rw [h0, map_zero]))
  have hcross : toMatRat K m n (rhoAlgEquiv K m n u⁻¹ p * q) =
      toMatRat K m n (p * rhoAlgEquiv K m n u⁻¹ q) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hqu0 hq0).mp hfix
  have heq : rhoAlgEquiv K m n u⁻¹ p * q = p * rhoAlgEquiv K m n u⁻¹ q :=
    toMatRat_injective K m n hcross
  have hdvd : q ∣ p * rhoAlgEquiv K m n u⁻¹ q := ⟨rhoAlgEquiv K m n u⁻¹ p, by rw [← heq, mul_comm]⟩
  have hqdvd : q ∣ rhoAlgEquiv K m n u⁻¹ q := dvd_of_isRelPrime_dvd_mul hrel.symm hdvd
  rcases hqdvd with ⟨d, hd⟩
  refine ⟨rhoAlgEquiv K m n u d, ?_⟩
  have happ := congrArg (rhoAlgEquiv K m n u) hd
  rw [map_mul] at happ
  have hcancel : rhoAlgEquiv K m n u (rhoAlgEquiv K m n u⁻¹ q) = q := by
    have hmul : rhoAlgEquiv K m n u (rhoAlgEquiv K m n u⁻¹ q) =
        rhoAlgEquiv K m n (u * u⁻¹) q := by
      rw [map_mul]
      rfl
    rw [hmul, mul_inv_cancel, map_one]
    rfl
  exact hcancel.symm.trans happ

/-- If `f = p / q ∈ K(Mat(n)^⊕m)^U` is written in lowest terms over an infinite field `K`,
then the restriction `π(q)` to the section `S_H` is nonzero. -/
theorem piSectionAlgHom_ne_zero_of_relPrime {K : Type*} [Field K] [Infinite K] {m n : ℕ}
    {p q : MatPoly K m n} (hq : q ≠ 0) (hrel : IsRelPrime p q)
    (hf : toMatRat K m n p / toMatRat K m n q ∈ uInvariantField K m n) :
    piSectionAlgHom K m n q ≠ 0 := by
  by_cases hm : m = 0
  · subst hm
    intro hpi
    let ι : TupleSectionPoly K 0 n →ₐ[K] MatPoly K 0 n :=
      MvPolynomial.aeval (fun idx : TupleSectionIdx 0 n ↦ MvPolynomial.X idx.1)
    have hcomp : ι.comp (piSectionAlgHom K 0 n) = AlgHom.id K (MatPoly K 0 n) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨l, _, _⟩
      exact Fin.elim0 l
    have hq0 : q = 0 := by
      calc q = AlgHom.id K (MatPoly K 0 n) q := rfl
        _ = ι (piSectionAlgHom K 0 n q) := (DFunLike.congr_fun hcomp q).symm
        _ = 0 := by rw [hpi, map_zero]
    exact hq hq0
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    intro hpi
    let D : MatPoly K m n := ∏ k : Fin n, cornerMinor (genericMatrix K m n ⟨0, hm_pos⟩) k
    have hqD_zero : q * D = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_zero, map_mul]
      let M : Fin m → Matrix (Fin n) (Fin n) K := fun l ↦ Matrix.of fun i j ↦ x (l, i, j)
      have hx : x = fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2 := by
        ext ⟨l, i, j⟩
        rfl
      rw [hx]
      by_cases hD : ∀ k : Fin n, cornerMinor (M ⟨0, hm_pos⟩) k ≠ 0
      · obtain ⟨u, hu, hsec₀⟩ := exists_unitriangular_conj_in_section (M ⟨0, hm_pos⟩) hD
        let M' : Fin m → Matrix (Fin n) (Fin n) K :=
          fun l ↦ (u⁻¹ : GL (Fin n) K).val * M l * (u : GL (Fin n) K).val
        have hsec : ∀ (l : Fin m) (i j : Fin n), l.val = 0 → j < Fin.rev i → M' l i j = 0 := by
          intro l i j hl hji
          have hl0 : l = ⟨0, hm_pos⟩ := Fin.ext hl
          subst hl0
          exact hsec₀ i j hji
        have heval_M' : MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M' p.1 p.2.1 p.2.2) q =
            0 := by
          rw [← eval_piSectionAlgHom_of_in_section K M' hsec q, hpi, map_zero]
        have heval_uq : MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2)
            (rhoAlgEquiv K m n u q) = 0 := by
          rw [rhoAlgEquiv_apply, eval_rhoAlgHom K m n u M q]
          exact heval_M'
        obtain ⟨d, hd⟩ := rhoAlgEquiv_dvd_of_mem_uInvariantField hq hrel hf hu
        have heval_q : MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2) q =
            0 := by
          rw [hd, map_mul, heval_uq, zero_mul]
        rw [heval_q, zero_mul]
      · push Not at hD
        obtain ⟨k, hk⟩ := hD
        have heval_D : MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2) D =
            0 := by
          simp only [D, map_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [ringHom_map_cornerMinor]
          have hmap : (genericMatrix K m n ⟨0, hm_pos⟩).map
              (MvPolynomial.eval (fun p : Fin m × Fin n × Fin n ↦ M p.1 p.2.1 p.2.2)) =
              M ⟨0, hm_pos⟩ := by
            ext i j
            simp
          rw [hmap]
          exact hk
        rw [heval_D, mul_zero]
    have hD_ne : D ≠ 0 := prod_cornerMinor_ne_zero K hm_pos
    rcases mul_eq_zero.mp hqD_zero with hq0 | hD0
    · exact hq hq0
    · exact hD_ne hD0

private lemma piSectionAlgHom_den_ne_zero (K : Type*) [Field K] [Infinite K] (m n : ℕ)
    (f : uInvariantField K m n) :
    piSectionAlgHom K m n (IsFractionRing.den (MatPoly K m n) f.val : MatPoly K m n) ≠ 0 := by
  have hden_ne : (IsFractionRing.den (MatPoly K m n) f.val : MatPoly K m n) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsFractionRing.den (MatPoly K m n) f.val).2
  have hrel := IsFractionRing.num_den_reduced (MatPoly K m n) f.val
  have heq : toMatRat K m n (IsFractionRing.num (MatPoly K m n) f.val) /
      toMatRat K m n (IsFractionRing.den (MatPoly K m n) f.val : MatPoly K m n) = f.val := by
    rw [toMatRat_def]
    exact IsFractionRing.mk'_num_den' (MatPoly K m n) f.val
  exact piSectionAlgHom_ne_zero_of_relPrime hden_ne hrel (heq.symm ▸ f.2)

private noncomputable def piInvariantFun (K : Type*) [Field K] (m n : ℕ)
    (f : uInvariantField K m n) : TupleSectionRat K m n :=
  toTupleSectionRat K m n
      (piSectionAlgHom K m n (IsFractionRing.num (MatPoly K m n) f.val)) /
    toTupleSectionRat K m n
      (piSectionAlgHom K m n (IsFractionRing.den (MatPoly K m n) f.val : MatPoly K m n))

private lemma toTupleSectionRat_injective (K : Type*) [Field K] (m n : ℕ) :
    Function.Injective (toTupleSectionRat K m n) := by
  rw [toTupleSectionRat_def]
  exact IsFractionRing.injective (TupleSectionPoly K m n) (TupleSectionRat K m n)

private lemma piInvariantFun_eq_div (K : Type*) [Field K] [Infinite K] (m n : ℕ)
    (f : uInvariantField K m n) {p q : MatPoly K m n}
    (hq : piSectionAlgHom K m n q ≠ 0)
    (hf : f.val = toMatRat K m n p / toMatRat K m n q) :
    piInvariantFun K m n f =
      toTupleSectionRat K m n (piSectionAlgHom K m n p) /
        toTupleSectionRat K m n (piSectionAlgHom K m n q) := by
  unfold piInvariantFun
  set a : MatPoly K m n := IsFractionRing.num (MatPoly K m n) f.val
  set b : MatPoly K m n := (IsFractionRing.den (MatPoly K m n) f.val : MatPoly K m n)
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (MatPoly K m n) f.val).2
  have hq_ne : q ≠ 0 := fun h ↦ hq (by rw [h, map_zero])
  have hpi_b : piSectionAlgHom K m n b ≠ 0 := piSectionAlgHom_den_ne_zero K m n f
  have hto_b : toMatRat K m n b ≠ 0 :=
    fun h ↦ hb_ne (toMatRat_injective K m n (by rw [h, map_zero]))
  have hto_q : toMatRat K m n q ≠ 0 :=
    fun h ↦ hq_ne (toMatRat_injective K m n (by rw [h, map_zero]))
  have hsec_b : toTupleSectionRat K m n (piSectionAlgHom K m n b) ≠ 0 :=
    fun h ↦ hpi_b (toTupleSectionRat_injective K m n (by rw [h, map_zero]))
  have hsec_q : toTupleSectionRat K m n (piSectionAlgHom K m n q) ≠ 0 :=
    fun h ↦ hq (toTupleSectionRat_injective K m n (by rw [h, map_zero]))
  have hfrac : toMatRat K m n a / toMatRat K m n b = toMatRat K m n p / toMatRat K m n q := by
    rw [← hf, toMatRat_def]
    exact IsFractionRing.mk'_num_den' (MatPoly K m n) f.val
  have hcross : a * q = p * b := by
    apply toMatRat_injective K m n
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hto_b hto_q).mp hfrac
  rw [div_eq_div_iff hsec_b hsec_q, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hcross]

/-- The restriction embedding `π : K(Mat(n)^⊕m)^U →ₐ[K] K(S_H)` of `U`-invariant rational
functions to the anti-lower-triangular section `S_H`. -/
noncomputable def piInvariantField (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    uInvariantField K m n →ₐ[K] TupleSectionRat K m n where
  toFun := piInvariantFun K m n
  map_one' := by
    have h1 : piSectionAlgHom K m n 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    rw [piInvariantFun_eq_div K m n 1 (p := 1) (q := 1) h1 (by simp)]
    simp
  map_zero' := by
    have h1 : piSectionAlgHom K m n 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    rw [piInvariantFun_eq_div K m n 0 (p := 0) (q := 1) h1 (by simp)]
    simp
  map_mul' x y := by
    set a₁ : MatPoly K m n := IsFractionRing.num (MatPoly K m n) x.val
    set b₁ : MatPoly K m n := (IsFractionRing.den (MatPoly K m n) x.val : MatPoly K m n)
    set a₂ : MatPoly K m n := IsFractionRing.num (MatPoly K m n) y.val
    set b₂ : MatPoly K m n := (IsFractionRing.den (MatPoly K m n) y.val : MatPoly K m n)
    have hpi₁ : piSectionAlgHom K m n b₁ ≠ 0 := piSectionAlgHom_den_ne_zero K m n x
    have hpi₂ : piSectionAlgHom K m n b₂ ≠ 0 := piSectionAlgHom_den_ne_zero K m n y
    have hpi₁₂ : piSectionAlgHom K m n (b₁ * b₂) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hpi₁ hpi₂
    have hx : x.val = toMatRat K m n a₁ / toMatRat K m n b₁ := by
      rw [toMatRat_def]
      exact (IsFractionRing.mk'_num_den' (MatPoly K m n) x.val).symm
    have hy : y.val = toMatRat K m n a₂ / toMatRat K m n b₂ := by
      rw [toMatRat_def]
      exact (IsFractionRing.mk'_num_den' (MatPoly K m n) y.val).symm
    have hxy : (x * y).val = toMatRat K m n (a₁ * a₂) / toMatRat K m n (b₁ * b₂) := by
      change x.val * y.val = _
      rw [hx, hy, map_mul, map_mul, div_mul_div_comm]
    rw [piInvariantFun_eq_div K m n (x * y) hpi₁₂ hxy,
      piInvariantFun_eq_div K m n x hpi₁ hx,
      piInvariantFun_eq_div K m n y hpi₂ hy,
      map_mul, map_mul, map_mul, map_mul, div_mul_div_comm]
  map_add' x y := by
    set a₁ : MatPoly K m n := IsFractionRing.num (MatPoly K m n) x.val
    set b₁ : MatPoly K m n := (IsFractionRing.den (MatPoly K m n) x.val : MatPoly K m n)
    set a₂ : MatPoly K m n := IsFractionRing.num (MatPoly K m n) y.val
    set b₂ : MatPoly K m n := (IsFractionRing.den (MatPoly K m n) y.val : MatPoly K m n)
    have hb₁ : b₁ ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (MatPoly K m n) x.val).2
    have hb₂ : b₂ ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den (MatPoly K m n) y.val).2
    have hto₁ : toMatRat K m n b₁ ≠ 0 :=
      fun h ↦ hb₁ (toMatRat_injective K m n (by rw [h, map_zero]))
    have hto₂ : toMatRat K m n b₂ ≠ 0 :=
      fun h ↦ hb₂ (toMatRat_injective K m n (by rw [h, map_zero]))
    have hpi₁ : piSectionAlgHom K m n b₁ ≠ 0 := piSectionAlgHom_den_ne_zero K m n x
    have hpi₂ : piSectionAlgHom K m n b₂ ≠ 0 := piSectionAlgHom_den_ne_zero K m n y
    have hpi₁₂ : piSectionAlgHom K m n (b₁ * b₂) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hpi₁ hpi₂
    have hsec₁ : toTupleSectionRat K m n (piSectionAlgHom K m n b₁) ≠ 0 :=
      fun h ↦ hpi₁ (toTupleSectionRat_injective K m n (by rw [h, map_zero]))
    have hsec₂ : toTupleSectionRat K m n (piSectionAlgHom K m n b₂) ≠ 0 :=
      fun h ↦ hpi₂ (toTupleSectionRat_injective K m n (by rw [h, map_zero]))
    have hx : x.val = toMatRat K m n a₁ / toMatRat K m n b₁ := by
      rw [toMatRat_def]
      exact (IsFractionRing.mk'_num_den' (MatPoly K m n) x.val).symm
    have hy : y.val = toMatRat K m n a₂ / toMatRat K m n b₂ := by
      rw [toMatRat_def]
      exact (IsFractionRing.mk'_num_den' (MatPoly K m n) y.val).symm
    have hxy : (x + y).val = toMatRat K m n (a₁ * b₂ + a₂ * b₁) / toMatRat K m n (b₁ * b₂) := by
      change x.val + y.val = _
      rw [hx, hy, div_add_div _ _ hto₁ hto₂, map_add, map_mul, map_mul, map_mul, mul_comm
        (toMatRat K m n b₁) (toMatRat K m n a₂)]
    rw [piInvariantFun_eq_div K m n (x + y) hpi₁₂ hxy,
      piInvariantFun_eq_div K m n x hpi₁ hx,
      piInvariantFun_eq_div K m n y hpi₂ hy,
      map_add, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_mul,
      div_add_div _ _ hsec₁ hsec₂,
      mul_comm (toTupleSectionRat K m n (piSectionAlgHom K m n b₁))
        (toTupleSectionRat K m n (piSectionAlgHom K m n a₂))]
  commutes' c := by
    have h1 : piSectionAlgHom K m n 1 ≠ 0 := by
      rw [map_one]
      exact one_ne_zero
    have hc : (algebraMap K (uInvariantField K m n) c).val =
        toMatRat K m n (algebraMap K (MatPoly K m n) c) / toMatRat K m n 1 := by
      rw [map_one, div_one, AlgHom.commutes]
      rfl
    rw [piInvariantFun_eq_div K m n (algebraMap K (uInvariantField K m n) c) h1 hc,
      map_one, map_one, div_one, AlgHom.commutes, AlgHom.commutes]

/-- The restriction embedding `π : K(Mat(n)^⊕m)^U →ₐ[K] K(S_H)` is injective. -/
theorem piInvariantField_injective (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    Function.Injective (piInvariantField K m n) :=
  (piInvariantField K m n).toRingHom.injective

/-- On `U`-invariant polynomials, `piInvariantField` agrees with `piSectionAlgHom`. -/
@[simp]
theorem piInvariantField_toMatRat (K : Type*) [Field K] [Infinite K] (m n : ℕ)
    (f : MatPoly K m n) (hf : toMatRat K m n f ∈ uInvariantField K m n) :
    piInvariantField K m n ⟨toMatRat K m n f, hf⟩ =
      toTupleSectionRat K m n (piSectionAlgHom K m n f) := by
  have h1 : piSectionAlgHom K m n 1 ≠ 0 := by
    rw [map_one]
    exact one_ne_zero
  change piInvariantFun K m n ⟨toMatRat K m n f, hf⟩ = _
  rw [piInvariantFun_eq_div K m n ⟨toMatRat K m n f, hf⟩ (p := f) (q := 1) h1 (by simp)]
  simp

end Papers.arxiv_2404_04944
