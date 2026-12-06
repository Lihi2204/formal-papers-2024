module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.DeterminantAsymptotics

/-!
# Determinant Perturbation and Exponential Decay Helpers

This module collects general real-matrix row/column operations, determinant perturbation bounds,
and polynomial-versus-exponential decay estimates used throughout Section 3.1 of
`arXiv:2406.01111v1`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2406_01111

/-- For $0 \le r < 1$ and $\varepsilon > 0$, we have $n r^n < \varepsilon$ for all sufficiently
large $n \in \mathbb{N}$. -/
theorem exists_nat_mul_pow_lt_of_lt_one {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (n : ℝ) * r ^ n < ε := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine ⟨1, fun n hn ↦ ?_⟩
    rw [zero_pow (by omega : n ≠ 0), mul_zero]
    exact hε
  · let s : ℝ := Real.sqrt r
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hs_lt1 : s < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt hr0 hr1
    have hs_sq : s ^ 2 = r := Real.sq_sqrt hr0
    let a : ℝ := s⁻¹ - 1
    have ha_pos : 0 < a := sub_pos.mpr (one_lt_inv₀ hs_pos |>.mpr hs_lt1)
    have hns_le : ∀ n : ℕ, (n : ℝ) * s ^ n ≤ 1 / a := by
      intro n
      have hbern : 1 + (n : ℝ) * a ≤ (1 + a) ^ n := one_add_mul_le_pow (by linarith) n
      have h1a : 1 + a = s⁻¹ := by dsimp [a]; ring
      rw [h1a, inv_pow] at hbern
      have hns : (n : ℝ) * a ≤ (s ^ n)⁻¹ := by linarith
      rw [le_div_iff₀ ha_pos, mul_assoc, mul_comm (s ^ n) a, ← mul_assoc]
      calc (n : ℝ) * a * s ^ n ≤ (s ^ n)⁻¹ * s ^ n :=
            mul_le_mul_of_nonneg_right hns (pow_nonneg hs_pos.le n)
        _ = 1 := inv_mul_cancel₀ (pow_pos hs_pos n).ne'
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε * a by positivity) hs_lt1
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hspow : s ^ n < ε * a :=
      (pow_le_pow_of_le_one hs_pos.le hs_lt1.le hn).trans_lt hn₀
    calc (n : ℝ) * r ^ n = (n : ℝ) * (s ^ 2) ^ n := by rw [hs_sq]
      _ = ((n : ℝ) * s ^ n) * s ^ n := by
          rw [← pow_mul, two_mul, pow_add]; ring
      _ ≤ (1 / a) * s ^ n := mul_le_mul_of_nonneg_right (hns_le n) (pow_nonneg hs_pos.le n)
      _ < (1 / a) * (ε * a) := mul_lt_mul_of_pos_left hspow (by positivity)
      _ = ε := by field_simp [ha_pos.ne']

private theorem transpose_updateRow_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m) (v : Fin n → ℝ) :
    (M.updateRow r v).transpose = M.transpose.updateCol r v := by
  ext c i
  by_cases hi : i = r <;> simp [hi]

private theorem transpose_updateCol_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : Fin n) (v : Fin m → ℝ) :
    (M.updateCol c v).transpose = M.transpose.updateRow c v := by
  ext j i
  by_cases hj : j = c <;> simp [hj]

/-- Subtracting one row from another distinct row leaves the determinant unchanged. -/
theorem det_updateRow_sub_row {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) :
    (M.updateRow r₁ (M r₁ - M r₂)).det = M.det := by
  rw [sub_eq_add_neg, Matrix.det_updateRow_add, Matrix.updateRow_eq_self]
  have hzero : (M.updateRow r₁ (-M r₂)).det = 0 := by
    rw [show -M r₂ = (-1 : ℝ) • M r₂ by simp, Matrix.det_updateRow_smul,
      Matrix.det_zero_of_row_eq hne.symm (by simp [Matrix.updateRow_ne hne.symm]), mul_zero]
  linarith

/-- Adding a scalar multiple of one row to another distinct row leaves the determinant
unchanged. -/
theorem det_updateRow_add_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) (a : ℝ) :
    (M.updateRow r₁ (fun c ↦ M r₁ c + a * M r₂ c)).det = M.det := by
  have hvec : (fun c ↦ M r₁ c + a * M r₂ c) = M r₁ + a • M r₂ := by
    ext c; simp [smul_eq_mul]
  have hzero : (M.updateRow r₁ (M r₂)).det = 0 :=
    Matrix.det_zero_of_row_eq hne.symm (by simp [Matrix.updateRow_ne hne.symm])
  rw [hvec, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    hzero, mul_zero, add_zero]

/-- Adding a scalar multiple of one column to another distinct column leaves the determinant
unchanged. -/
theorem det_updateCol_add_smul {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    {c₁ c₂ : Fin m} (hne : c₁ ≠ c₂) (a : ℝ) :
    (M.updateCol c₁ (fun r ↦ M r c₁ + a * M r c₂)).det = M.det := by
  rw [← Matrix.det_transpose (M.updateCol c₁ _), ← Matrix.det_transpose M,
    transpose_updateCol_eq]
  exact det_updateRow_add_smul M.transpose hne a

/-- Determinant bound when row `k` has `v c₀ = 0` and `|v c| ≤ E` for all `c`, column `c₀`
has `|M r c₀| ≤ 1` for `r ≠ k`, and all other entries `(r ≠ k, c ≠ c₀)` have `|M r c| ≤ B`. -/
theorem abs_det_updateRow_zeroCol_bound {m : ℕ} (hm : 2 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ)
    (k c₀ : Fin m) (v : Fin m → ℝ) {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hvc₀ : v c₀ = 0) (hcol : ∀ r, r ≠ k → |M r c₀| ≤ 1)
    (hM : ∀ r c, r ≠ k → c ≠ c₀ → |M r c| ≤ B) (hv : ∀ c, |v c| ≤ E) :
    |(M.updateRow k v).det| ≤ (m.factorial : ℝ) * B ^ (m - 2) * E := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      |(Equiv.Perm.sign σ : ℝ) * ∏ c : Fin m, (M.updateRow k v) (σ c) c| ≤
        B ^ (m - 2) * E := by
    intro σ _
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
    let ck : Fin m := σ.symm k
    have hσck : σ ck = k := Equiv.apply_symm_apply σ k
    by_cases hck_eq : ck = c₀
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ck)]
      have h0 : |(M.updateRow k v) (σ ck) ck| = 0 := by
        rw [hσck, Matrix.updateRow_self, hck_eq, hvc₀, abs_zero]
      rw [h0, zero_mul]
      exact mul_nonneg (pow_nonneg hB _) hE
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ck)]
      have hc₀_mem : c₀ ∈ Finset.univ.erase ck :=
        Finset.mem_erase.mpr ⟨Ne.symm hck_eq, Finset.mem_univ c₀⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase ck) _ hc₀_mem]
      have hck_term : |(M.updateRow k v) (σ ck) ck| ≤ E := by
        rw [hσck, Matrix.updateRow_self]
        exact hv ck
      have hσc₀_ne : σ c₀ ≠ k := fun h ↦ hck_eq (σ.injective (hσck.trans h.symm))
      have hc₀_term : |(M.updateRow k v) (σ c₀) c₀| ≤ 1 := by
        rw [Matrix.updateRow_ne hσc₀_ne]
        exact hcol (σ c₀) hσc₀_ne
      have hrest_term :
          ∏ c ∈ (Finset.univ.erase ck).erase c₀, |(M.updateRow k v) (σ c) c| ≤ B ^ (m - 2) := by
        have hcard : ((Finset.univ.erase ck).erase c₀).card = m - 2 := by
          rw [Finset.card_erase_of_mem hc₀_mem, Finset.card_erase_of_mem (Finset.mem_univ ck),
            Finset.card_univ, Fintype.card_fin]
          omega
        calc ∏ c ∈ (Finset.univ.erase ck).erase c₀, |(M.updateRow k v) (σ c) c|
            ≤ ∏ _c ∈ (Finset.univ.erase ck).erase c₀, B := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c hc ↦ ?_
              have hc1 : c ≠ c₀ := (Finset.mem_erase.mp hc).1
              have hc2 : c ≠ ck := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              have hσc_ne : σ c ≠ k := fun h ↦ hc2 (σ.injective (h.trans hσck.symm))
              rw [Matrix.updateRow_ne hσc_ne]
              exact hM (σ c) c hσc_ne hc1
          _ = B ^ (m - 2) := by rw [Finset.prod_const, hcard]
      calc |(M.updateRow k v) (σ ck) ck| *
            (|(M.updateRow k v) (σ c₀) c₀| *
              ∏ c ∈ (Finset.univ.erase ck).erase c₀, |(M.updateRow k v) (σ c) c|)
          ≤ E * (1 * B ^ (m - 2)) :=
            mul_le_mul hck_term (mul_le_mul hc₀_term hrest_term (by positivity) zero_le_one)
              (by positivity) hE
        _ = B ^ (m - 2) * E := by ring
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ c : Fin m, (M.updateRow k v) (σ c) c|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) *
          ∏ c : Fin m, (M.updateRow k v) (σ c) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), B ^ (m - 2) * E :=
        Finset.sum_le_sum hterm
    _ = (m.factorial : ℝ) * B ^ (m - 2) * E := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Adding the sum of all columns in `S` (with `c₁ ∉ S`) to column `c₁` leaves the determinant
unchanged. -/
theorem det_updateCol_add_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c₁ : Fin m) (S : Finset (Fin m)) (hnot : c₁ ∉ S) :
    (M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ S, M r c)).det = M.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have hac : c₁ ≠ a := fun h ↦ hnot (h ▸ Finset.mem_insert_self a S')
    have hcnot' : c₁ ∉ S' := fun h ↦ hnot (Finset.mem_insert_of_mem h)
    have hstep := det_updateCol_add_smul (M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ S', M r c))
      hac 1
    have heq : (M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ S', M r c)).updateCol c₁
        (fun r ↦ (M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ S', M r c)) r c₁ +
          1 * (M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ S', M r c)) r a) =
        M.updateCol c₁ (fun r ↦ M r c₁ + ∑ c ∈ insert a S', M r c) := by
      ext r c
      by_cases hc : c = c₁
      · subst hc
        simp [Matrix.updateCol_self, Matrix.updateCol_ne hac.symm, Finset.sum_insert ha]
        ring
      · simp [Matrix.updateCol_ne hc]
    rw [heq] at hstep
    rw [hstep]
    exact ih hcnot'

/-- Adding the sum of all rows in `S` (with `r₁ ∉ S`) to row `r₁` leaves the determinant
unchanged. -/
theorem det_updateRow_add_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (r₁ : Fin m) (S : Finset (Fin m)) (hnot : r₁ ∉ S) :
    (M.updateRow r₁ (fun c ↦ M r₁ c + ∑ r ∈ S, M r c)).det = M.det := by
  rw [← Matrix.det_transpose (M.updateRow r₁ _), ← Matrix.det_transpose M,
    transpose_updateRow_eq]
  exact det_updateCol_add_sum M.transpose r₁ S hnot

/-- Subtracting the sum of all columns in `S` (with `c₁ ∉ S`) from column `c₁` leaves the
determinant unchanged. -/
theorem det_updateCol_sub_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c₁ : Fin m) (S : Finset (Fin m)) (hnot : c₁ ∉ S) :
    (M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ S, M r c)).det = M.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have hac : c₁ ≠ a := fun h ↦ hnot (h ▸ Finset.mem_insert_self a S')
    have hcnot' : c₁ ∉ S' := fun h ↦ hnot (Finset.mem_insert_of_mem h)
    have hstep := det_updateCol_add_smul (M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ S', M r c))
      hac (-1)
    have heq : (M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ S', M r c)).updateCol c₁
        (fun r ↦ (M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ S', M r c)) r c₁ +
          (-1) * (M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ S', M r c)) r a) =
        M.updateCol c₁ (fun r ↦ M r c₁ - ∑ c ∈ insert a S', M r c) := by
      ext r c
      by_cases hc : c = c₁
      · subst hc
        simp [Matrix.updateCol_self, Matrix.updateCol_ne hac.symm, Finset.sum_insert ha]
        ring
      · simp [Matrix.updateCol_ne hc]
    rw [heq] at hstep
    rw [hstep]
    exact ih hcnot'

/-- Subtracting the sum of all rows in `S` (with `r₁ ∉ S`) from row `r₁` leaves the determinant
unchanged. -/
theorem det_updateRow_sub_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (r₁ : Fin m) (S : Finset (Fin m)) (hnot : r₁ ∉ S) :
    (M.updateRow r₁ (fun c ↦ M r₁ c - ∑ r ∈ S, M r c)).det = M.det := by
  rw [← Matrix.det_transpose (M.updateRow r₁ _), ← Matrix.det_transpose M,
    transpose_updateRow_eq]
  exact det_updateCol_sub_sum M.transpose r₁ S hnot

/-- Determinant bound when one column has entries bounded by `E` and all other columns have
entries bounded by `B`: $|\det A| \le m! \cdot B^{m-1} \cdot E$. -/
theorem abs_det_updateCol_bound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m) (v : Fin m → ℝ) {B E : ℝ} (hE : 0 ≤ E)
    (hM : ∀ r c, c ≠ k → |M r c| ≤ B) (hv : ∀ r, |v r| ≤ E) :
    |(M.updateCol k v).det| ≤ (m.factorial : ℝ) * B ^ (m - 1) * E := by
  rw [Matrix.det_apply]
  simp_rw [Units.smul_def, zsmul_eq_mul]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      |(Equiv.Perm.sign σ : ℝ) * ∏ r : Fin m, (M.updateCol k v) (σ r) r| ≤
        B ^ (m - 1) * E := by
    intro σ _
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term : |(M.updateCol k v) (σ k) k| ≤ E := by
      simp only [Matrix.updateCol_self]
      exact hv (σ k)
    have hrest_term : ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c| ≤
        B ^ (m - 1) := by
      calc ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c|
          ≤ ∏ _c ∈ Finset.univ.erase k, B := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c hc ↦ ?_
            have hne : c ≠ k := (Finset.mem_erase.mp hc).1
            simp only [Matrix.updateCol_ne hne]
            exact hM (σ c) c hne
        _ = B ^ (m - 1) := by simp
    calc |(M.updateCol k v) (σ k) k| *
          ∏ c ∈ Finset.univ.erase k, |(M.updateCol k v) (σ c) c|
        ≤ E * B ^ (m - 1) := mul_le_mul hk_term hrest_term (by positivity) hE
      _ = B ^ (m - 1) * E := mul_comm _ _
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (M.updateCol k v) (σ r) r|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℝ) *
          ∏ r : Fin m, (M.updateCol k v) (σ r) r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), B ^ (m - 1) * E :=
        Finset.sum_le_sum hterm
    _ = (m.factorial : ℝ) * B ^ (m - 1) * E := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-- Perturbing one column of a matrix by `δ` changes the determinant by at most
`m! * B^{m-1} * E` when all other columns have entries bounded by `B` and `|v r - M r k| ≤ E`. -/
theorem abs_det_updateCol_sub_det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m) (v : Fin m → ℝ) {B E : ℝ} (hE : 0 ≤ E)
    (hM : ∀ r c, c ≠ k → |M r c| ≤ B) (hdiff : ∀ r, |v r - M r k| ≤ E) :
    |(M.updateCol k v).det - M.det| ≤ (m.factorial : ℝ) * B ^ (m - 1) * E := by
  have hsub : (M.updateCol k v).det - M.det =
      (M.updateCol k (fun r ↦ v r - M r k)).det := by
    have hv : v = (fun r ↦ M r k) + (fun r ↦ v r - M r k) := by ext r; simp
    have hself : M.updateCol k (fun r ↦ M r k) = M := by
      ext r c; by_cases hc : c = k <;> simp [hc]
    conv_lhs => rw [hv, Matrix.det_updateCol_add, hself]
    ring
  rw [hsub]
  exact abs_det_updateCol_bound M k (fun r ↦ v r - M r k) hE hM hdiff

/-- Perturbing one row of a matrix changes the determinant by at most
`m! * B^{m-1} * E` when all other rows have entries bounded by `B` and `|v c - M k c| ≤ E`. -/
theorem abs_det_updateRow_sub_det_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (k : Fin m) (v : Fin m → ℝ) {B E : ℝ} (hE : 0 ≤ E)
    (hM : ∀ r c, r ≠ k → |M r c| ≤ B) (hdiff : ∀ c, |v c - M k c| ≤ E) :
    |(M.updateRow k v).det - M.det| ≤ (m.factorial : ℝ) * B ^ (m - 1) * E := by
  rw [← Matrix.det_transpose (M.updateRow k v), ← Matrix.det_transpose M,
    transpose_updateRow_eq]
  exact abs_det_updateCol_sub_det_le M.transpose k v hE
    (fun r c hr ↦ hM c r hr) (fun c ↦ hdiff c)

end Papers.arxiv_2406_01111
