module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Dmitry Zheltkov,
   Alexander Osinsky, "Accelerated alternating minimization algorithm for low-rank
   approximations in the Chebyshev norm", arXiv:2410.05247 (v1),
   https://arxiv.org/abs/2410.05247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05247.Defs

/-!
# Interchange Sign-Alternation Lemma and Row-Permutation Invariance

Formalization of the Appendix B interchange sign-alternation machinery from
Morozov–Zheltkov–Osinsky, *Accelerated alternating minimization algorithm for low-rank
approximations in the Chebyshev norm*, together with the permutation and sorting invariance of
determinant-weighted sign alternation:

* `snocRow`: appending a row `h` to an `(r + 1) × r` matrix `Vhat` to form `[Vhat; hᵀ]`.
* `omitRowDet_updateRow_self`, `omitRowDet_submatrix_perm`, `omitRowDet_updateRow_swap`:
  row-omission minor identities under row updates and row permutations.
* `determinants_lemma` (`lemma:determinants_lemma`): incompatibility of simultaneous negative
  four-minor sign products for three distinct indices.
* `table_properties` (`lemma:lemma_table_properties`): three-case sign propagation in the
  replacement sign table.
* `table_alternating_signs` (`lemma:table_alternating_signs`): inductive existence of an
  alternating row in a `{-1, 1}` matrix satisfying the three-case propagation property.
* `interchange_sign_alternate` (`lemma:interchange_sign_alternate`): existence of a
  row-replacement index preserving sign alternation.
* `alternatingSigns_mul_omitRowDet_perm`, `alternatingSigns_mul_omitRowDet_swap_adj`,
  `exists_strictMono_alternatingSigns_of_injective`, `exists_strictMono_replace_alternatingSigns`:
  permutation/sorting invariance and strictly increasing row-replacement corollary.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_05247

open scoped Matrix

/-! ### Auxiliary sign and power identities -/

private theorem neg_one_pow_mul_self (a : ℕ) : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem neg_one_pow_add_succ_mul (a b : ℕ) :
    (-1 : ℝ) ^ (a + b + 1) * (-1 : ℝ) ^ (a + b) = -1 := by
  calc (-1 : ℝ) ^ (a + b + 1) * (-1 : ℝ) ^ (a + b)
      = (-1 : ℝ) * ((-1 : ℝ) ^ (a + b) * (-1 : ℝ) ^ (a + b)) := by rw [pow_succ]; ring
    _ = -1 := by rw [neg_one_pow_mul_self, mul_one]

private theorem real_sign_neg_one_pow (a : ℕ) : Real.sign ((-1 : ℝ) ^ a) = (-1 : ℝ) ^ a := by
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · rw [pow_mul]
    norm_num
  · rw [pow_succ, pow_mul]
    norm_num [Real.sign_neg, Real.sign_one]

private theorem real_sign_eq_neg_one_iff {x : ℝ} : Real.sign x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [Real.sign_of_neg hx, hx]
  · simp
  · norm_num [Real.sign_of_pos hx, not_lt.mpr hx.le]

private theorem real_sign_sq_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sign (x * x) = 1 :=
  Real.sign_of_pos (mul_self_pos.mpr hx)

private theorem real_sign_eq_one_or_neg_one {x : ℝ} (hx : x ≠ 0) :
    Real.sign x = 1 ∨ Real.sign x = -1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact Or.inr (Real.sign_of_neg h)
  · exact Or.inl (Real.sign_of_pos h)

private theorem real_sign_eq_self_of_pm {s : ℝ} (hs : s = 1 ∨ s = -1) : Real.sign s = s := by
  rcases hs with rfl | rfl <;> norm_num [Real.sign_neg, Real.sign_one]

private theorem real_sign_ne_neg_one_pow_iff {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    Real.sign x ≠ (-1 : ℝ) ^ m ↔ Real.sign x = (-1 : ℝ) ^ (m + 1) := by
  rcases real_sign_eq_one_or_neg_one hx with h | h <;>
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩ <;>
    simp [h, pow_succ, pow_mul] <;> norm_num

/-! ### Appending a row and Chebyshev preservation -/

/-- Append a row `h : Fin r → ℝ` to the bottom of `Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ`,
forming the `(r + 2) × r` matrix `[Vhat; hᵀ]`. -/
def snocRow {r : ℕ} (Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ) (h : Fin r → ℝ) :
    Matrix (Fin (r + 2)) (Fin r) ℝ :=
  Matrix.of (Fin.snoc Vhat h)

/-- Definitional unfolding of `snocRow`. -/
theorem snocRow_def {r : ℕ} (Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ) (h : Fin r → ℝ) :
    snocRow Vhat h = Matrix.of (Fin.snoc Vhat h) := by
  rfl

/-- Initial `r + 1` rows of `snocRow Vhat h` coincide with `Vhat`. -/
@[simp]
theorem snocRow_castSucc {r : ℕ} (Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ) (h : Fin r → ℝ)
    (i : Fin (r + 1)) : snocRow Vhat h i.castSucc = Vhat i :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin r → ℝ) h Vhat i

/-- Last row of `snocRow Vhat h` is `h`. -/
@[simp]
theorem snocRow_last {r : ℕ} (Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ) (h : Fin r → ℝ) :
    snocRow Vhat h (Fin.last (r + 1)) = h :=
  Fin.snoc_last (α := fun _ ↦ Fin r → ℝ) h Vhat

/-- If `[Vhat; hᵀ]` is Chebyshev, then `Vhat` is Chebyshev. -/
theorem isChebyshev_of_snocRow {r : ℕ} {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} {h : Fin r → ℝ}
    (hV : (snocRow Vhat h).IsChebyshev) : Vhat.IsChebyshev := by
  have hsub : (snocRow Vhat h).submatrix Fin.castSuccEmb id = Vhat := by
    ext i j
    simp
  rw [← hsub]
  exact hV.submatrix_rows Fin.castSuccEmb ⟨Fin.castSuccEmb⟩

/-- If `[Vhat; hᵀ]` is Chebyshev, then replacing any row `k` of `Vhat` by `h` yields a Chebyshev
matrix. -/
theorem isChebyshev_updateRow_of_snocRow {r : ℕ} {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ}
    {h : Fin r → ℝ} (hV : (snocRow Vhat h).IsChebyshev) (k : Fin (r + 1)) :
    (Vhat.updateRow k h).IsChebyshev := by
  classical
  let f : Fin (r + 1) → Fin (r + 2) := fun i ↦ if i = k then Fin.last (r + 1) else i.castSucc
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · exact ha.trans hb.symm
    · simp only [f, ha, hb, ite_true, ite_false] at hab
      exact absurd hab.symm (Fin.castSucc_ne_last b)
    · simp only [f, ha, hb, ite_true, ite_false] at hab
      exact absurd hab (Fin.castSucc_ne_last a)
    · simp only [f, ha, hb, ite_false] at hab
      exact Fin.castSucc_injective _ hab
  have hsub : (snocRow Vhat h).submatrix (⟨f, hf_inj⟩ : Fin (r + 1) ↪ Fin (r + 2)) id =
      Vhat.updateRow k h := by
    ext i j
    by_cases hi : i = k
    · subst hi
      simp [f]
    · simp [f, hi]
  rw [← hsub]
  exact hV.submatrix_rows ⟨f, hf_inj⟩ ⟨Fin.castSuccEmb⟩

/-! ### Row-omission determinant identities -/

private def prependCol {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (c : Fin (r + 1) → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i ↦ Fin.cons (c i) (V i)

private theorem det_prependCol_single {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (j : Fin (r + 1)) :
    (prependCol V (Pi.single j 1)).det = (-1 : ℝ) ^ (j : ℕ) * V.omitRowDet j := by
  classical
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single j]
  · have hsub : (prependCol V (Pi.single j 1)).submatrix j.succAbove Fin.succ = V.omitRow j := by
      ext a b
      simp [prependCol, Matrix.omitRow_apply]
    rw [hsub]
    simp [prependCol, Matrix.omitRowDet_def]
  · intro i _ hij
    simp [prependCol, Pi.single_eq_of_ne hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- Updating the omitted row `j` does not change `V.omitRowDet j`. -/
theorem omitRowDet_updateRow_self {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (j : Fin (r + 1)) (h : Fin r → ℝ) :
    (V.updateRow j h).omitRowDet j = V.omitRowDet j := by
  rw [Matrix.omitRowDet_def, Matrix.omitRowDet_def]
  congr 1
  ext a b
  simp [Matrix.omitRow_apply]

/-- Row-permutation formula for `omitRowDet`: permuting the rows of `V` by `σ` multiplies
`omitRowDet j` by `σ.sign * (-1) ^ (j + σ j)` and shifts the omitted index to `σ j`. -/
theorem omitRowDet_submatrix_perm {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (σ : Equiv.Perm (Fin (r + 1))) (j : Fin (r + 1)) :
    (V.submatrix σ id).omitRowDet j =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ ((j : ℕ) + (σ j : ℕ)) * V.omitRowDet (σ j) := by
  classical
  have hM : prependCol (V.submatrix σ id) (Pi.single j 1) =
      (prependCol V (Pi.single (σ j) 1)).submatrix σ id := by
    ext a b
    refine Fin.cases ?_ (fun c ↦ ?_) b
    · simp only [prependCol, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.cons_zero]
      by_cases haj : a = j
      · subst haj
        simp
      · have hne : σ a ≠ σ j := fun h ↦ haj (σ.injective h)
        simp [Pi.single_eq_of_ne haj, Pi.single_eq_of_ne hne]
    · simp [prependCol]
  have hdet := congr_arg Matrix.det hM
  rw [det_prependCol_single, Matrix.det_permute, det_prependCol_single] at hdet
  calc (V.submatrix σ id).omitRowDet j
      = (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * (V.submatrix σ id).omitRowDet j) := by
          rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = (-1 : ℝ) ^ (j : ℕ) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((-1 : ℝ) ^ (σ j : ℕ) * V.omitRowDet (σ j))) := by
          rw [hdet]
    _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ ((j : ℕ) + (σ j : ℕ)) *
          V.omitRowDet (σ j) := by
          rw [pow_add]
          ring

/-- Symmetry identity for replacement minors: for `i ≠ j`,
`(V.updateRow j h).omitRowDet i = (-1) ^ (i + j + 1) * (V.updateRow i h).omitRowDet j`. -/
theorem omitRowDet_updateRow_swap {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (h : Fin r → ℝ) {i j : Fin (r + 1)} (hij : i ≠ j) :
    (V.updateRow j h).omitRowDet i =
      (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * (V.updateRow i h).omitRowDet j := by
  let W₁ : Matrix (Fin (r + 1)) (Fin r) ℝ := (V.updateRow j h).updateRow i 0
  let W₂ : Matrix (Fin (r + 1)) (Fin r) ℝ := (V.updateRow i h).updateRow j 0
  have hW₁ : W₁.omitRowDet i = (V.updateRow j h).omitRowDet i :=
    omitRowDet_updateRow_self (V.updateRow j h) i 0
  have hW₂ : W₂.omitRowDet j = (V.updateRow i h).omitRowDet j :=
    omitRowDet_updateRow_self (V.updateRow i h) j 0
  have hperm : W₂ = W₁.submatrix (Equiv.swap i j) id := by
    ext l c
    by_cases hli : l = i
    · subst hli
      simp [W₁, W₂, hij, hij.symm]
    · by_cases hlj : l = j
      · subst hlj
        simp [W₁, W₂]
      · simp [W₁, W₂, Equiv.swap_apply_of_ne_of_ne hli hlj, hli, hlj]
  have hdet := omitRowDet_submatrix_perm W₁ (Equiv.swap i j) j
  rw [← hperm, Equiv.Perm.sign_swap hij, Equiv.swap_apply_right, hW₁, hW₂] at hdet
  have hcast : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
  rw [hcast] at hdet
  have hpow : (-1 : ℝ) * (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) := by
    rw [Nat.add_comm (j : ℕ) (i : ℕ), pow_succ, mul_comm]
  rw [hpow] at hdet
  calc (V.updateRow j h).omitRowDet i
      = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) *
          ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * (V.updateRow j h).omitRowDet i) := by
          rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * (V.updateRow i h).omitRowDet j := by
          rw [← hdet]

/-! ### Multilinearity of `omitRowDet` in a single non-omitted row -/

private theorem prependCol_updateRow_of_ne {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) (u : Fin r → ℝ) :
    prependCol (W.updateRow a u) (Pi.single b 1) =
      (prependCol W (Pi.single b 1)).updateRow a (Fin.cons 0 u) := by
  ext l c
  by_cases hla : l = a
  · subst hla
    refine Fin.cases ?_ (fun d ↦ ?_) c
    · simp [prependCol, Pi.single_eq_of_ne hab]
    · simp [prependCol]
  · refine Fin.cases ?_ (fun d ↦ ?_) c <;> simp [prependCol, hla]

private theorem omitRowDet_updateRow_add {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) (u v : Fin r → ℝ) :
    (W.updateRow a (u + v)).omitRowDet b =
      (W.updateRow a u).omitRowDet b + (W.updateRow a v).omitRowDet b := by
  have hcons : (Fin.cons (0 : ℝ) (u + v) : Fin (r + 1) → ℝ) =
      (Fin.cons (0 : ℝ) u : Fin (r + 1) → ℝ) + (Fin.cons (0 : ℝ) v : Fin (r + 1) → ℝ) := by
    ext c
    refine Fin.cases ?_ (fun d ↦ ?_) c <;> simp
  have hdet : (-1 : ℝ) ^ (b : ℕ) * (W.updateRow a (u + v)).omitRowDet b =
      (-1 : ℝ) ^ (b : ℕ) * (W.updateRow a u).omitRowDet b +
      (-1 : ℝ) ^ (b : ℕ) * (W.updateRow a v).omitRowDet b := by
    rw [← det_prependCol_single, ← det_prependCol_single, ← det_prependCol_single,
      prependCol_updateRow_of_ne W hab, prependCol_updateRow_of_ne W hab,
      prependCol_updateRow_of_ne W hab, hcons, Matrix.det_updateRow_add]
  have hmul := congr_arg ((-1 : ℝ) ^ (b : ℕ) * ·) hdet
  simp only [mul_add, ← mul_assoc, neg_one_pow_mul_self, one_mul] at hmul
  exact hmul

private theorem omitRowDet_updateRow_smul {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) (c : ℝ) (u : Fin r → ℝ) :
    (W.updateRow a (c • u)).omitRowDet b = c * (W.updateRow a u).omitRowDet b := by
  have hcons : Fin.cons (0 : ℝ) (c • u) = c • Fin.cons (0 : ℝ) u := by
    ext k
    refine Fin.cases ?_ (fun d ↦ ?_) k <;> simp
  have hdet : (-1 : ℝ) ^ (b : ℕ) * (W.updateRow a (c • u)).omitRowDet b =
      c * ((-1 : ℝ) ^ (b : ℕ) * (W.updateRow a u).omitRowDet b) := by
    rw [← det_prependCol_single, ← det_prependCol_single,
      prependCol_updateRow_of_ne W hab, prependCol_updateRow_of_ne W hab,
      hcons, Matrix.det_updateRow_smul]
  calc (W.updateRow a (c • u)).omitRowDet b
      = (-1 : ℝ) ^ (b : ℕ) * ((-1 : ℝ) ^ (b : ℕ) * (W.updateRow a (c • u)).omitRowDet b) := by
          rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    _ = (-1 : ℝ) ^ (b : ℕ) * (c * ((-1 : ℝ) ^ (b : ℕ) * (W.updateRow a u).omitRowDet b)) := by
          rw [hdet]
    _ = c * (((-1 : ℝ) ^ (b : ℕ) * (-1 : ℝ) ^ (b : ℕ)) * (W.updateRow a u).omitRowDet b) := by
          ring
    _ = c * (W.updateRow a u).omitRowDet b := by
          rw [neg_one_pow_mul_self, one_mul]

private theorem omitRowDet_updateRow_zero {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) :
    (W.updateRow a 0).omitRowDet b = 0 := by
  have h := omitRowDet_updateRow_smul W hab 0 0
  simpa using h

private theorem omitRowDet_updateRow_sum {r : ℕ} {ι : Type*} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) (s : Finset ι) (f : ι → Fin r → ℝ) :
    (W.updateRow a (∑ t ∈ s, f t)).omitRowDet b =
      ∑ t ∈ s, (W.updateRow a (f t)).omitRowDet b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [omitRowDet_updateRow_zero W hab]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, omitRowDet_updateRow_add W hab, ih, Finset.sum_insert hx]

private theorem omitRowDet_updateRow_row_zero {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b l : Fin (r + 1)} (hab : a ≠ b) (hla : l ≠ a) (hlb : l ≠ b) :
    (W.updateRow a (W l)).omitRowDet b = 0 := by
  have hM : (prependCol (W.updateRow a (W l)) (Pi.single b 1)).det = 0 := by
    refine Matrix.det_zero_of_row_eq (i := a) (j := l) hla.symm ?_
    ext c
    refine Fin.cases ?_ (fun d ↦ ?_) c
    · simp [prependCol, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hlb]
    · simp [prependCol, hla]
  rw [det_prependCol_single] at hM
  have hpow : (-1 : ℝ) ^ (b : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp hM).resolve_left hpow

private theorem omitRowDet_updateRow_row_other {r : ℕ} (W : Matrix (Fin (r + 1)) (Fin r) ℝ)
    {a b : Fin (r + 1)} (hab : a ≠ b) :
    (W.updateRow a (W b)).omitRowDet b =
      (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + 1) * W.omitRowDet a := by
  have hswap := omitRowDet_updateRow_swap W (W b) hab.symm
  rw [Matrix.updateRow_eq_self, Nat.add_comm (b : ℕ) (a : ℕ)] at hswap
  exact hswap

private theorem exists_row_linear_comb {r : ℕ} {W : Matrix (Fin (r + 1)) (Fin r) ℝ}
    (hW : W.IsChebyshev) (a : Fin (r + 1)) :
    ∃ c : Fin (r + 1) → ℝ, W a = ∑ l ∈ Finset.univ.erase a, c l • W l := by
  classical
  let u : Fin r → ℝ := (W.omitRow a)ᵀ⁻¹ *ᵥ W a
  have hdetT : (W.omitRow a)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hW.det_omitRow_ne_zero a
  have hmul : (W.omitRow a)ᵀ *ᵥ u = W a := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT),
      Matrix.one_mulVec]
  let c : Fin (r + 1) → ℝ :=
    fun l ↦ if h : l = a then 0 else u (Classical.choose (Fin.exists_succAbove_eq h))
  refine ⟨c, ?_⟩
  ext col
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum_eq : ∑ l ∈ Finset.univ.erase a, c l * W l col =
      ∑ m : Fin r, u m * W (a.succAbove m) col := by
    have h1 : c a * W a col + ∑ l ∈ Finset.univ.erase a, c l * W l col =
        c a * W a col + ∑ m : Fin r, c (a.succAbove m) * W (a.succAbove m) col := by
      rw [Finset.add_sum_erase _ (fun l ↦ c l * W l col) (Finset.mem_univ a),
        Fin.sum_univ_succAbove (fun l ↦ c l * W l col) a]
    have h2 : ∑ l ∈ Finset.univ.erase a, c l * W l col =
        ∑ m : Fin r, c (a.succAbove m) * W (a.succAbove m) col := add_left_cancel h1
    rw [h2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hne : a.succAbove m ≠ a := Fin.succAbove_ne a m
    have hcm : c (a.succAbove m) = u m := by
      simp only [c]
      split_ifs with h
      · exact absurd h hne
      · rw [Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq h))]
    rw [hcm]
  rw [hsum_eq]
  have hcol := congr_fun hmul col
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.omitRow_apply] at hcol
  rw [← hcol]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-! ### Appendix B: Determinant, table, and interchange sign-alternation lemmas -/

/-- Determinant incompatibility lemma: for `[Vhat; hᵀ]` Chebyshev and pairwise distinct
`i, j, k : Fin (r + 1)`, the products `Dh k i * D i * Dh k j * D j` and
`Dh i k * D k * Dh i j * D j` cannot both have sign `-1`. -/
theorem determinants_lemma {r : ℕ} {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} {h : Fin r → ℝ}
    (hV : (snocRow Vhat h).IsChebyshev) {i j k : Fin (r + 1)}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (Real.sign ((Vhat.updateRow k h).omitRowDet i * Vhat.omitRowDet i *
          (Vhat.updateRow k h).omitRowDet j * Vhat.omitRowDet j) = -1 ∧
        Real.sign ((Vhat.updateRow i h).omitRowDet k * Vhat.omitRowDet k *
          (Vhat.updateRow i h).omitRowDet j * Vhat.omitRowDet j) = -1) := by
  classical
  rintro ⟨hneg1, hneg2⟩
  have hlt1 : (Vhat.updateRow k h).omitRowDet i * Vhat.omitRowDet i *
      (Vhat.updateRow k h).omitRowDet j * Vhat.omitRowDet j < 0 :=
    real_sign_eq_neg_one_iff.mp hneg1
  have hlt2 : (Vhat.updateRow i h).omitRowDet k * Vhat.omitRowDet k *
      (Vhat.updateRow i h).omitRowDet j * Vhat.omitRowDet j < 0 :=
    real_sign_eq_neg_one_iff.mp hneg2
  have hVhat : Vhat.IsChebyshev := isChebyshev_of_snocRow hV
  have hVj : (Vhat.updateRow j h).IsChebyshev := isChebyshev_updateRow_of_snocRow hV j
  let S : Finset (Fin (r + 1)) := ((Finset.univ.erase k).erase i).erase j
  have hS_mem : ∀ l ∈ S, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    intro l hl
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hl
    exact ⟨hl.2.1, hl.1, hl.2.2⟩
  -- Relation 1 (`eq:relation_ijk_1`): `Vhat k = α • Vhat i + γ • Vhat j + ∑ l ∈ S, c l • Vhat l`
  obtain ⟨c, hc⟩ := exists_row_linear_comb hVhat k
  set α : ℝ := c i
  set γ : ℝ := c j
  have hrel1 : Vhat k = α • Vhat i + γ • Vhat j + ∑ l ∈ S, c l • Vhat l := by
    have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have hj_mem : j ∈ (Finset.univ.erase k).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
    rw [hc, ← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    abel
  -- Relation 2 (`eq:relation_ijk_2`): `Vhat i = β • Vhat k + τ • h + ∑ l ∈ S, d l • Vhat l`
  obtain ⟨d, hd⟩ := exists_row_linear_comb hVj i
  set β : ℝ := d k
  set τ : ℝ := d j
  have hrel2 : Vhat i = β • Vhat k + τ • h + ∑ l ∈ S, d l • Vhat l := by
    have hWi : (Vhat.updateRow j h) i = Vhat i := Matrix.updateRow_ne hij
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hj_mem : j ∈ (Finset.univ.erase i).erase k :=
      Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩⟩
    have hS_eq : ((Finset.univ.erase i).erase k).erase j = S := by
      ext l
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    rw [hWi, ← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hj_mem, hS_eq] at hd
    rw [Matrix.updateRow_ne hjk.symm, Matrix.updateRow_self] at hd
    have hsum_S : ∑ l ∈ S, d l • (Vhat.updateRow j h) l = ∑ l ∈ S, d l • Vhat l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Matrix.updateRow_ne (hS_mem l hl).2.1]
    rw [hsum_S] at hd
    rw [hd]
    abel
  -- Identity 1: `D i = α * (-1)^(k + i + 1) * D k` and `D j = γ * (-1)^(k + j + 1) * D k`
  have hDi_Dk : Vhat.omitRowDet i =
      α * (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) * Vhat.omitRowDet k := by
    have hstep := congr_arg (fun u ↦ (Vhat.updateRow k u).omitRowDet i) hrel1
    rw [Matrix.updateRow_eq_self, omitRowDet_updateRow_add Vhat hik.symm,
      omitRowDet_updateRow_add Vhat hik.symm, omitRowDet_updateRow_smul Vhat hik.symm,
      omitRowDet_updateRow_smul Vhat hik.symm, omitRowDet_updateRow_sum Vhat hik.symm,
      omitRowDet_updateRow_row_other Vhat hik.symm,
      omitRowDet_updateRow_row_zero Vhat hik.symm hjk hij.symm] at hstep
    have hzero : ∑ l ∈ S, (Vhat.updateRow k (c l • Vhat l)).omitRowDet i = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [omitRowDet_updateRow_smul Vhat hik.symm,
        omitRowDet_updateRow_row_zero Vhat hik.symm (hS_mem l hl).2.2 (hS_mem l hl).1, mul_zero]
    rw [hzero] at hstep
    linarith
  have hDj_Dk : Vhat.omitRowDet j =
      γ * (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ) + 1) * Vhat.omitRowDet k := by
    have hstep := congr_arg (fun u ↦ (Vhat.updateRow k u).omitRowDet j) hrel1
    rw [Matrix.updateRow_eq_self, omitRowDet_updateRow_add Vhat hjk.symm,
      omitRowDet_updateRow_add Vhat hjk.symm, omitRowDet_updateRow_smul Vhat hjk.symm,
      omitRowDet_updateRow_smul Vhat hjk.symm, omitRowDet_updateRow_sum Vhat hjk.symm,
      omitRowDet_updateRow_row_zero Vhat hjk.symm hik hij,
      omitRowDet_updateRow_row_other Vhat hjk.symm] at hstep
    have hzero : ∑ l ∈ S, (Vhat.updateRow k (c l • Vhat l)).omitRowDet j = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [omitRowDet_updateRow_smul Vhat hjk.symm,
        omitRowDet_updateRow_row_zero Vhat hjk.symm (hS_mem l hl).2.2 (hS_mem l hl).2.1, mul_zero]
    rw [hzero] at hstep
    linarith
  have hγ_ne : γ ≠ 0 := by
    intro hγ0
    rw [hγ0, zero_mul, zero_mul] at hDj_Dk
    exact hVhat.omitRowDet_ne_zero j hDj_Dk
  -- Identity 2: `Dh k j = -β * Dh i j`
  let W : Matrix (Fin (r + 1)) (Fin r) ℝ := Vhat.updateRow k h
  have hW_i : W i = Vhat i := Matrix.updateRow_ne hik
  have hW_j : W j = Vhat j := Matrix.updateRow_ne hjk
  have hW_k : W k = h := Matrix.updateRow_self
  have hDhkj_Dhij : W.omitRowDet j = -β * (Vhat.updateRow i h).omitRowDet j := by
    have hstep := congr_arg (fun u ↦ (W.updateRow i u).omitRowDet j) hrel2
    rw [← hW_i, Matrix.updateRow_eq_self, omitRowDet_updateRow_add W hij,
      omitRowDet_updateRow_add W hij, omitRowDet_updateRow_smul W hij,
      omitRowDet_updateRow_smul W hij, omitRowDet_updateRow_sum W hij] at hstep
    have htau : (W.updateRow i h).omitRowDet j = 0 := by
      rw [← hW_k]
      exact omitRowDet_updateRow_row_zero W hij hik.symm hjk.symm
    have hzero : ∑ l ∈ S, (W.updateRow i (d l • Vhat l)).omitRowDet j = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hWl : W l = Vhat l := Matrix.updateRow_ne (hS_mem l hl).2.2
      rw [omitRowDet_updateRow_smul W hij, ← hWl,
        omitRowDet_updateRow_row_zero W hij (hS_mem l hl).1 (hS_mem l hl).2.1, mul_zero]
    have hswapM : W.updateRow i (Vhat k) =
        (Vhat.updateRow i h).submatrix (Equiv.swap i k) id := by
      ext l col
      by_cases hli : l = i
      · subst hli
        simp [W, hik.symm]
      · by_cases hlk : l = k
        · subst hlk
          simp [W, hik.symm]
        · simp [W, Equiv.swap_apply_of_ne_of_ne hli hlk, hli, hlk]
    have hbeta : (W.updateRow i (Vhat k)).omitRowDet j = -(Vhat.updateRow i h).omitRowDet j := by
      rw [hswapM, omitRowDet_submatrix_perm, Equiv.Perm.sign_swap hik,
        Equiv.swap_apply_of_ne_of_ne hij.symm hjk]
      have hcast : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
      rw [hcast, pow_add, neg_one_pow_mul_self]
      ring
    rw [hbeta, htau, hzero] at hstep
    linarith
  -- Deduce `α * β < 0` from Identities 1 & 2 and `hneg1`, `hneg2`
  have hswap_ik : W.omitRowDet i =
      (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) * (Vhat.updateRow i h).omitRowDet k := by
    have hs := omitRowDet_updateRow_swap Vhat h hik
    rw [Nat.add_comm (i : ℕ) (k : ℕ)] at hs
    exact hs
  have hprod1 : W.omitRowDet i * Vhat.omitRowDet i * W.omitRowDet j * Vhat.omitRowDet j =
      -(α * β) * ((Vhat.updateRow i h).omitRowDet k * Vhat.omitRowDet k *
        (Vhat.updateRow i h).omitRowDet j * Vhat.omitRowDet j) := by
    rw [hswap_ik, hDi_Dk, hDhkj_Dhij]
    have hsq : (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) * (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) = 1 :=
      neg_one_pow_mul_self _
    calc ((-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) * (Vhat.updateRow i h).omitRowDet k) *
            (α * (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) * Vhat.omitRowDet k) *
            (-β * (Vhat.updateRow i h).omitRowDet j) * Vhat.omitRowDet j
        = -(α * β) * (((-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) *
            (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1)) *
            ((Vhat.updateRow i h).omitRowDet k * Vhat.omitRowDet k *
              (Vhat.updateRow i h).omitRowDet j * Vhat.omitRowDet j)) := by ring
      _ = -(α * β) * ((Vhat.updateRow i h).omitRowDet k * Vhat.omitRowDet k *
            (Vhat.updateRow i h).omitRowDet j * Vhat.omitRowDet j) := by rw [hsq, one_mul]
  have hαβ_neg : α * β < 0 := by
    change W.omitRowDet i * Vhat.omitRowDet i * W.omitRowDet j * Vhat.omitRowDet j < 0 at hlt1
    nlinarith
  -- Relation 3 (`eq:relation_ijk_3`): eliminate `Vhat k` to get Identity 4
  have hrel3 : (1 - α * β) • Vhat i =
      (β * γ) • Vhat j + τ • h + ∑ l ∈ S, (β * c l + d l) • Vhat l := by
    ext col
    have h1 := congr_fun hrel1 col
    have h2 := congr_fun hrel2 col
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1 h2 ⊢
    have hsum : ∑ l ∈ S, (β * c l + d l) * Vhat l col =
        β * (∑ l ∈ S, c l * Vhat l col) + ∑ l ∈ S, d l * Vhat l col := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    have hsub : (1 - α * β) * Vhat i col = Vhat i col - α * β * Vhat i col := by ring
    rw [hsub]
    conv_lhs => arg 1; rw [h2, h1]
    ring
  have hDhkj_Dhki : (1 - α * β) * W.omitRowDet j =
      (β * γ) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * W.omitRowDet i := by
    have hstep := congr_arg (fun u ↦ (W.updateRow i u).omitRowDet j) hrel3
    rw [omitRowDet_updateRow_smul W hij, ← hW_i, Matrix.updateRow_eq_self,
      omitRowDet_updateRow_add W hij, omitRowDet_updateRow_add W hij,
      omitRowDet_updateRow_smul W hij, omitRowDet_updateRow_smul W hij,
      omitRowDet_updateRow_sum W hij, ← hW_j, omitRowDet_updateRow_row_other W hij] at hstep
    have htau : (W.updateRow i h).omitRowDet j = 0 := by
      rw [← hW_k]
      exact omitRowDet_updateRow_row_zero W hij hik.symm hjk.symm
    have hzero : ∑ l ∈ S, (W.updateRow i ((β * c l + d l) • Vhat l)).omitRowDet j = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hWl : W l = Vhat l := Matrix.updateRow_ne (hS_mem l hl).2.2
      rw [omitRowDet_updateRow_smul W hij, ← hWl,
        omitRowDet_updateRow_row_zero W hij (hS_mem l hl).1 (hS_mem l hl).2.1, mul_zero]
    rw [htau, hzero] at hstep
    linarith
  -- Combine `γ * D i = α * (-1)^(i + j) * D j` with `hDhkj_Dhki` to derive contradiction
  have hγDi_αDj : γ * Vhat.omitRowDet i =
      α * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * Vhat.omitRowDet j := by
    rw [hDi_Dk, hDj_Dk]
    have hpow : (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) =
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ) + 1) := by
      calc (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1)
          = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ) + 1) *
              ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) := by
              rw [neg_one_pow_mul_self, mul_one]
        _ = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ) + 1) := by
              simp only [pow_add]
              ring
    rw [hpow]
    ring
  have hprod2_γ : γ * ((1 - α * β) * (Vhat.omitRowDet i * W.omitRowDet j)) =
      γ * (-(α * β) * (Vhat.omitRowDet j * W.omitRowDet i)) := by
    calc γ * ((1 - α * β) * (Vhat.omitRowDet i * W.omitRowDet j))
        = (γ * Vhat.omitRowDet i) * ((1 - α * β) * W.omitRowDet j) := by ring
      _ = (α * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * Vhat.omitRowDet j) *
            ((β * γ) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * W.omitRowDet i) := by
            rw [hγDi_αDj, hDhkj_Dhki]
      _ = γ * (α * β * ((-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) * (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) *
            (Vhat.omitRowDet j * W.omitRowDet i)) := by ring
      _ = γ * (-(α * β) * (Vhat.omitRowDet j * W.omitRowDet i)) := by
            rw [neg_one_pow_add_succ_mul]
            ring
  have hprod2 : (1 - α * β) * (Vhat.omitRowDet i * W.omitRowDet j) =
      -(α * β) * (Vhat.omitRowDet j * W.omitRowDet i) :=
    mul_left_cancel₀ hγ_ne hprod2_γ
  have hfinal : (1 - α * β) *
      (W.omitRowDet i * Vhat.omitRowDet i * W.omitRowDet j * Vhat.omitRowDet j) =
      -(α * β) * (Vhat.omitRowDet j * W.omitRowDet i) ^ 2 := by
    calc (1 - α * β) * (W.omitRowDet i * Vhat.omitRowDet i * W.omitRowDet j * Vhat.omitRowDet j)
        = ((1 - α * β) * (Vhat.omitRowDet i * W.omitRowDet j)) *
            (Vhat.omitRowDet j * W.omitRowDet i) := by ring
      _ = (-(α * β) * (Vhat.omitRowDet j * W.omitRowDet i)) *
            (Vhat.omitRowDet j * W.omitRowDet i) := by rw [hprod2]
      _ = -(α * β) * (Vhat.omitRowDet j * W.omitRowDet i) ^ 2 := by ring
  have hsq_nonneg : 0 ≤ (Vhat.omitRowDet j * W.omitRowDet i) ^ 2 := sq_nonneg _
  change W.omitRowDet i * Vhat.omitRowDet i * W.omitRowDet j * Vhat.omitRowDet j < 0 at hlt1
  nlinarith

/-- Sign-table propagation lemma: if `j ↦ what j * Vhat.omitRowDet j` has alternating signs and
the replacement sequence at `k` fails sign alternation at the pair `(i, j)`, then sign
alternation holds at the corresponding pairs in rows `j` (when `i = k`), `i` (when `j = k`), or
both `i` and `j` (when `i, j ≠ k`). -/
theorem table_properties {r : ℕ} {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} {h : Fin r → ℝ}
    (hV : (snocRow Vhat h).IsChebyshev) {what : Fin (r + 1) → ℝ} {ξ : ℝ}
    (halt : AlternatingSigns fun t : Fin (r + 1) ↦ what t * Vhat.omitRowDet t)
    {i j k : Fin (r + 1)}
    (hcond : Real.sign (Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i *
      Function.update what k ξ j * (Vhat.updateRow k h).omitRowDet j) =
      (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1)) :
    (i = k →
      Real.sign (Function.update what j ξ i * (Vhat.updateRow j h).omitRowDet i *
        Function.update what j ξ j * (Vhat.updateRow j h).omitRowDet j) =
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) ∧
    (j = k →
      Real.sign (Function.update what i ξ j * (Vhat.updateRow i h).omitRowDet j *
        Function.update what i ξ i * (Vhat.updateRow i h).omitRowDet i) =
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ))) ∧
    (i ≠ k → j ≠ k →
      Real.sign (Function.update what i ξ k * (Vhat.updateRow i h).omitRowDet k *
        Function.update what i ξ j * (Vhat.updateRow i h).omitRowDet j) =
        (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ)) ∧
      Real.sign (Function.update what j ξ k * (Vhat.updateRow j h).omitRowDet k *
        Function.update what j ξ i * (Vhat.updateRow j h).omitRowDet i) =
        (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) := by
  have hVhat : Vhat.IsChebyshev := isChebyshev_of_snocRow hV
  have hwhat_ne : ∀ t : Fin (r + 1), what t ≠ 0 := fun t ht ↦ by
    have h0 := halt.ne_zero t
    simp [ht] at h0
  have halt_pair : ∀ a b : Fin (r + 1),
      Real.sign (what a * Vhat.omitRowDet a * (what b * Vhat.omitRowDet b)) =
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) :=
    alternatingSigns_iff_sign_mul.mp halt
  have hij : i ≠ j := by
    intro heq
    subst heq
    have hsq : 0 ≤ Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i *
        Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i := by
      have hrew : Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i *
          Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i =
          (Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i) ^ 2 := by ring
      rw [hrew]
      exact sq_nonneg _
    have hpow : (-1 : ℝ) ^ ((i : ℕ) + (i : ℕ) + 1) = -1 := by
      rw [pow_succ, ← two_mul, pow_mul]
      norm_num
    rw [hpow, real_sign_eq_neg_one_iff] at hcond
    linarith
  have hcase1 : ∀ {a b : Fin (r + 1)}, a ≠ b →
      Real.sign (Function.update what a ξ a * (Vhat.updateRow a h).omitRowDet a *
        Function.update what a ξ b * (Vhat.updateRow a h).omitRowDet b) =
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + 1) →
      Real.sign (Function.update what b ξ a * (Vhat.updateRow b h).omitRowDet a *
        Function.update what b ξ b * (Vhat.updateRow b h).omitRowDet b) =
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) := by
    intro a b hab hc
    rw [Function.update_self, omitRowDet_updateRow_self, Function.update_of_ne hab.symm] at hc
    have halt_ab := halt_pair a b
    have hmul : Real.sign ((what a * Vhat.omitRowDet a * (what b * Vhat.omitRowDet b)) *
        (ξ * Vhat.omitRowDet a * what b * (Vhat.updateRow a h).omitRowDet b)) = -1 := by
      rw [real_sign_mul, halt_ab, hc, mul_comm, neg_one_pow_add_succ_mul]
    have hregroup : (what a * Vhat.omitRowDet a * (what b * Vhat.omitRowDet b)) *
        (ξ * Vhat.omitRowDet a * what b * (Vhat.updateRow a h).omitRowDet b) =
        ((what b * Vhat.omitRowDet a) * (what b * Vhat.omitRowDet a)) *
        (ξ * what a * Vhat.omitRowDet b * (Vhat.updateRow a h).omitRowDet b) := by ring
    rw [hregroup, real_sign_mul,
      real_sign_sq_of_ne_zero (mul_ne_zero (hwhat_ne b) (hVhat.omitRowDet_ne_zero a)),
      one_mul] at hmul
    rw [Function.update_of_ne hab, Function.update_self, omitRowDet_updateRow_self,
      omitRowDet_updateRow_swap Vhat h hab]
    have hrew : what a * ((-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + 1) *
        (Vhat.updateRow a h).omitRowDet b) * ξ * Vhat.omitRowDet b =
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + 1) *
          (ξ * what a * Vhat.omitRowDet b * (Vhat.updateRow a h).omitRowDet b) := by ring
    rw [hrew, real_sign_mul, real_sign_neg_one_pow, hmul, pow_succ]
    ring
  have hcase3 : ∀ {a b : Fin (r + 1)}, a ≠ b → a ≠ k → b ≠ k →
      Real.sign (Function.update what k ξ a * (Vhat.updateRow k h).omitRowDet a *
        Function.update what k ξ b * (Vhat.updateRow k h).omitRowDet b) =
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ) + 1) →
      Real.sign (Function.update what a ξ k * (Vhat.updateRow a h).omitRowDet k *
        Function.update what a ξ b * (Vhat.updateRow a h).omitRowDet b) =
        (-1 : ℝ) ^ ((k : ℕ) + (b : ℕ)) := by
    intro a b hab hak hbk hc
    rw [Function.update_of_ne hak, Function.update_of_ne hbk] at hc
    rw [Function.update_of_ne hak.symm, Function.update_of_ne hab.symm]
    have hprod_ne : what k * (Vhat.updateRow a h).omitRowDet k * what b *
        (Vhat.updateRow a h).omitRowDet b ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (hwhat_ne k)
        ((isChebyshev_updateRow_of_snocRow hV a).omitRowDet_ne_zero k)) (hwhat_ne b))
        ((isChebyshev_updateRow_of_snocRow hV a).omitRowDet_ne_zero b)
    by_contra hne
    have hneg_alt : Real.sign (what k * (Vhat.updateRow a h).omitRowDet k * what b *
        (Vhat.updateRow a h).omitRowDet b) = (-1 : ℝ) ^ ((k : ℕ) + (b : ℕ) + 1) :=
      (real_sign_ne_neg_one_pow_iff hprod_ne ((k : ℕ) + (b : ℕ))).mp hne
    have hdet1 : Real.sign ((Vhat.updateRow k h).omitRowDet a * Vhat.omitRowDet a *
        (Vhat.updateRow k h).omitRowDet b * Vhat.omitRowDet b) = -1 := by
      have hm : Real.sign ((what a * (Vhat.updateRow k h).omitRowDet a * what b *
          (Vhat.updateRow k h).omitRowDet b) *
          (what a * Vhat.omitRowDet a * (what b * Vhat.omitRowDet b))) = -1 := by
        rw [real_sign_mul, hc, halt_pair a b, neg_one_pow_add_succ_mul]
      have hreg : (what a * (Vhat.updateRow k h).omitRowDet a * what b *
          (Vhat.updateRow k h).omitRowDet b) *
          (what a * Vhat.omitRowDet a * (what b * Vhat.omitRowDet b)) =
          ((what a * what b) * (what a * what b)) *
          ((Vhat.updateRow k h).omitRowDet a * Vhat.omitRowDet a *
            (Vhat.updateRow k h).omitRowDet b * Vhat.omitRowDet b) := by ring
      rw [hreg, real_sign_mul,
        real_sign_sq_of_ne_zero (mul_ne_zero (hwhat_ne a) (hwhat_ne b)), one_mul] at hm
      exact hm
    have hdet2 : Real.sign ((Vhat.updateRow a h).omitRowDet k * Vhat.omitRowDet k *
        (Vhat.updateRow a h).omitRowDet b * Vhat.omitRowDet b) = -1 := by
      have hm : Real.sign ((what k * (Vhat.updateRow a h).omitRowDet k * what b *
          (Vhat.updateRow a h).omitRowDet b) *
          (what k * Vhat.omitRowDet k * (what b * Vhat.omitRowDet b))) = -1 := by
        rw [real_sign_mul, hneg_alt, halt_pair k b, neg_one_pow_add_succ_mul]
      have hreg : (what k * (Vhat.updateRow a h).omitRowDet k * what b *
          (Vhat.updateRow a h).omitRowDet b) *
          (what k * Vhat.omitRowDet k * (what b * Vhat.omitRowDet b)) =
          ((what k * what b) * (what k * what b)) *
          ((Vhat.updateRow a h).omitRowDet k * Vhat.omitRowDet k *
            (Vhat.updateRow a h).omitRowDet b * Vhat.omitRowDet b) := by ring
      rw [hreg, real_sign_mul,
        real_sign_sq_of_ne_zero (mul_ne_zero (hwhat_ne k) (hwhat_ne b)), one_mul] at hm
      exact hm
    exact determinants_lemma hV hab hak hbk ⟨hdet1, hdet2⟩
  refine ⟨fun hik ↦ ?_, fun hjk ↦ ?_, fun hik hjk ↦ ?_⟩
  · subst hik
    exact hcase1 hij hcond
  · subst hjk
    have hcond_sym : Real.sign (Function.update what j ξ j * (Vhat.updateRow j h).omitRowDet j *
        Function.update what j ξ i * (Vhat.updateRow j h).omitRowDet i) =
        (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ) + 1) := by
      rw [Nat.add_comm (j : ℕ) (i : ℕ)]
      convert hcond using 2
      ring
    have hres := hcase1 hij.symm hcond_sym
    rw [Nat.add_comm (j : ℕ) (i : ℕ)] at hres
    exact hres
  · refine ⟨hcase3 hij hik hjk hcond, ?_⟩
    have hcond_sym : Real.sign (Function.update what k ξ j * (Vhat.updateRow k h).omitRowDet j *
        Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i) =
        (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ) + 1) := by
      rw [Nat.add_comm (j : ℕ) (i : ℕ)]
      convert hcond using 2
      ring
    exact hcase3 hij.symm hjk hik hcond_sym

private theorem alternatingSigns_of_pm_ref {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hpm : ∀ a : Fin (m + 1), x a = 1 ∨ x a = -1) (c : Fin (m + 1))
    (href : ∀ a : Fin (m + 1), x c * x a = (-1 : ℝ) ^ ((c : ℕ) + (a : ℕ))) :
    AlternatingSigns x := by
  rw [alternatingSigns_def]
  refine ⟨x c * (-1 : ℝ) ^ (c : ℕ), ?_, fun a ↦ ?_⟩
  · rcases hpm c with h | h <;> rcases Nat.even_or_odd' (c : ℕ) with ⟨q, hq | hq⟩ <;>
      simp [h, hq, pow_succ, pow_mul]
  · have hxc_sq : x c * x c = 1 := by rcases hpm c with h | h <;> norm_num [h]
    rw [real_sign_eq_self_of_pm (hpm a)]
    calc x a = (x c * x c) * x a := by rw [hxc_sq, one_mul]
      _ = x c * (x c * x a) := by ring
      _ = x c * (-1 : ℝ) ^ ((c : ℕ) + (a : ℕ)) := by rw [href a]
      _ = x c * (-1 : ℝ) ^ (c : ℕ) * (-1 : ℝ) ^ (a : ℕ) := by rw [pow_add]; ring

/-- Combinatorial sign-table lemma: every `(n + 1) × (n + 1)` matrix with entries in `{-1, 1}`
satisfying the three-case sign propagation property contains a row with alternating signs. -/
theorem table_alternating_signs {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hpm : ∀ k i : Fin (n + 1), S k i = 1 ∨ S k i = -1)
    (hprop : ∀ i j k : Fin (n + 1),
      S k i * S k j = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) →
        (i = k → S j k * S j j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ))) ∧
        (j = k → S i k * S i i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) ∧
        (i ≠ k → j ≠ k → i ≠ j →
          S i k * S i j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ)) ∧
          S j k * S j i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ)))) :
    ∃ k : Fin (n + 1), AlternatingSigns (S k) := by
  induction n with
  | zero =>
    refine ⟨0, alternatingSigns_of_pm_ref (hpm 0) 0 fun a ↦ ?_⟩
    fin_cases a
    rcases hpm 0 0 with h | h <;> simp [h]
  | succ m ih =>
    let S' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := S.submatrix Fin.castSucc Fin.castSucc
    have hpm' : ∀ k i : Fin (m + 1), S' k i = 1 ∨ S' k i = -1 := fun k i ↦
      hpm k.castSucc i.castSucc
    have hprop' : ∀ i j k : Fin (m + 1),
        S' k i * S' k j = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) →
          (i = k → S' j k * S' j j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ))) ∧
          (j = k → S' i k * S' i i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) ∧
          (i ≠ k → j ≠ k → i ≠ j →
            S' i k * S' i j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ)) ∧
            S' j k * S' j i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) := by
      intro i j k hcond
      have hres := hprop i.castSucc j.castSucc k.castSucc (by simpa [S'] using hcond)
      refine ⟨fun hik ↦ by simpa [S'] using hres.1 (congr_arg Fin.castSucc hik),
        fun hjk ↦ by simpa [S'] using hres.2.1 (congr_arg Fin.castSucc hjk),
        fun hik hjk hij ↦ ?_⟩
      have h3 := hres.2.2 (fun h ↦ hik (Fin.castSucc_inj.mp h))
        (fun h ↦ hjk (Fin.castSucc_inj.mp h)) (fun h ↦ hij (Fin.castSucc_inj.mp h))
      simpa [S'] using h3
    obtain ⟨t, ht⟩ := ih S' hpm' hprop'
    have ht_pair : ∀ a b : Fin (m + 1),
        S t.castSucc a.castSucc * S t.castSucc b.castSucc = (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) := by
      intro a b
      have hsign := alternatingSigns_iff_sign_mul.mp ht a b
      have hprod_pm : S' t a * S' t b = 1 ∨ S' t a * S' t b = -1 := by
        rcases hpm' t a with h1 | h1 <;> rcases hpm' t b with h2 | h2 <;> simp [h1, h2]
      rw [real_sign_eq_self_of_pm hprod_pm] at hsign
      simpa [S'] using hsign
    set t' : Fin (m + 2) := t.castSucc
    set last : Fin (m + 2) := Fin.last (m + 1)
    by_cases hgood : S t' t' * S t' last = (-1 : ℝ) ^ ((t' : ℕ) + (last : ℕ))
    · refine ⟨t', alternatingSigns_of_pm_ref (hpm t') t' fun a ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · exact hgood
      · simpa [t'] using ht_pair t i
    · have hprod_ne : S t' t' * S t' last ≠ 0 := by
        rcases hpm t' t' with h1 | h1 <;> rcases hpm t' last with h2 | h2 <;>
          simp [h1, h2]
      have hprod_pm : S t' t' * S t' last = 1 ∨ S t' t' * S t' last = -1 := by
        rcases hpm t' t' with h1 | h1 <;> rcases hpm t' last with h2 | h2 <;>
          simp [h1, h2]
      have hbad_t : S t' t' * S t' last = (-1 : ℝ) ^ ((t' : ℕ) + (last : ℕ) + 1) := by
        have hne_sign : Real.sign (S t' t' * S t' last) ≠ (-1 : ℝ) ^ ((t' : ℕ) + (last : ℕ)) := by
          rwa [real_sign_eq_self_of_pm hprod_pm]
        have hbad_sign := (real_sign_ne_neg_one_pow_iff hprod_ne _).mp hne_sign
        rwa [real_sign_eq_self_of_pm hprod_pm] at hbad_sign
      have hbad_all : ∀ i : Fin (m + 1),
          S t' i.castSucc * S t' last = (-1 : ℝ) ^ ((i.castSucc : ℕ) + (last : ℕ) + 1) := by
        intro i
        have hsq : S t' t' * S t' t' = 1 := by rcases hpm t' t' with h | h <;> norm_num [h]
        calc S t' i.castSucc * S t' last
            = (S t' i.castSucc * S t' t') * (S t' t' * S t' last) := by
                rw [mul_assoc, ← mul_assoc (S t' t'), hsq, one_mul]
          _ = (-1 : ℝ) ^ ((i : ℕ) + (t : ℕ)) *
                (-1 : ℝ) ^ ((t' : ℕ) + (last : ℕ) + 1) := by
                rw [ht_pair i t, hbad_t]
          _ = (-1 : ℝ) ^ ((i.castSucc : ℕ) + (last : ℕ) + 1) := by
                simp only [t', Fin.val_castSucc]
                rw [← pow_add]
                have hexp : (i : ℕ) + (t : ℕ) + ((t : ℕ) + (last : ℕ) + 1) =
                    ((i : ℕ) + (last : ℕ) + 1) + 2 * (t : ℕ) := by omega
                rw [hexp, pow_add, pow_mul]
                norm_num
      refine ⟨last, alternatingSigns_of_pm_ref (hpm last) t' fun a ↦ ?_⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · exact (hprop t' last t' hbad_t).1 rfl
      · by_cases hit : i = t
        · subst hit
          have hsq : S last t' * S last t' = 1 := by
            rcases hpm last t' with h | h <;> norm_num [h]
          have hpow : (-1 : ℝ) ^ ((t' : ℕ) + (t' : ℕ)) = 1 := by
            rw [← two_mul, pow_mul]
            norm_num
          change S last t' * S last t' = (-1 : ℝ) ^ ((t' : ℕ) + (t' : ℕ))
          rw [hsq, hpow]
        · have hne1 : i.castSucc ≠ t' := fun h ↦ hit (Fin.castSucc_inj.mp h)
          have hne2 : last ≠ t' := (Fin.castSucc_ne_last t).symm
          have hne3 : i.castSucc ≠ last := Fin.castSucc_ne_last i
          exact ((hprop i.castSucc last t' (hbad_all i)).2.2 hne1 hne2 hne3).2

/-- **Interchange sign-alternation lemma**: if `[Vhat; hᵀ]` is Chebyshev, `what` has nonzero
entries, `ξ ≠ 0`, and `j ↦ what j * Vhat.omitRowDet j` has alternating signs, then there exists
`k : Fin (r + 1)` such that replacing row `k` of `Vhat` by `h` and entry `k` of `what` by `ξ`
preserves sign alternation. -/
theorem interchange_sign_alternate {r : ℕ}
    {Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ} {h : Fin r → ℝ}
    (hV : (snocRow Vhat h).IsChebyshev)
    {what : Fin (r + 1) → ℝ} (hwhat : ∀ j : Fin (r + 1), what j ≠ 0)
    {ξ : ℝ} (hξ : ξ ≠ 0)
    (halt : AlternatingSigns fun j : Fin (r + 1) ↦ what j * Vhat.omitRowDet j) :
    ∃ k : Fin (r + 1),
      AlternatingSigns fun j : Fin (r + 1) ↦
        Function.update what k ξ j * (Vhat.updateRow k h).omitRowDet j := by
  let S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun k i ↦
      Real.sign (Function.update what k ξ i * (Vhat.updateRow k h).omitRowDet i)
  have hpm : ∀ k i : Fin (r + 1), S k i = 1 ∨ S k i = -1 := by
    intro k i
    have hw_ne : Function.update what k ξ i ≠ 0 := by
      by_cases hik : i = k
      · subst hik; simpa using hξ
      · rw [Function.update_of_ne hik]; exact hwhat i
    have hD_ne : (Vhat.updateRow k h).omitRowDet i ≠ 0 :=
      (isChebyshev_updateRow_of_snocRow hV k).omitRowDet_ne_zero i
    exact real_sign_eq_one_or_neg_one (mul_ne_zero hw_ne hD_ne)
  have hS_mul : ∀ k a b : Fin (r + 1),
      S k a * S k b =
        Real.sign (Function.update what k ξ a * (Vhat.updateRow k h).omitRowDet a *
          Function.update what k ξ b * (Vhat.updateRow k h).omitRowDet b) := by
    intro k a b
    simp only [S, Matrix.of_apply, ← real_sign_mul, mul_assoc]
  have hprop : ∀ i j k : Fin (r + 1),
      S k i * S k j = (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) →
        (i = k → S j k * S j j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ))) ∧
        (j = k → S i k * S i i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) ∧
        (i ≠ k → j ≠ k → i ≠ j →
          S i k * S i j = (-1 : ℝ) ^ ((k : ℕ) + (j : ℕ)) ∧
          S j k * S j i = (-1 : ℝ) ^ ((k : ℕ) + (i : ℕ))) := by
    intro i j k hcond
    rw [hS_mul] at hcond
    have htp := table_properties hV halt hcond
    refine ⟨fun hik ↦ ?_, fun hjk ↦ ?_, fun hik hjk _ ↦ ?_⟩
    · rw [hS_mul]
      simpa [hik] using htp.1 hik
    · rw [hS_mul]
      have hres := htp.2.1 hjk
      rw [Nat.add_comm (i : ℕ) (j : ℕ)] at hres
      simpa [hjk] using hres
    · rw [hS_mul, hS_mul]
      exact htp.2.2 hik hjk
  obtain ⟨k, hk⟩ := table_alternating_signs S hpm hprop
  obtain ⟨σ, hσ, hsign⟩ := (alternatingSigns_def _).mp hk
  refine ⟨k, (alternatingSigns_def _).mpr ⟨σ, hσ, fun j ↦ ?_⟩⟩
  have hj := hsign j
  rw [real_sign_eq_self_of_pm (hpm k j)] at hj
  exact hj

/-! ### Permutation and sorting invariance of determinant-weighted sign alternation -/

private theorem alternatingSigns_mul_omitRowDet_perm_of {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (w : Fin (r + 1) → ℝ)
    (σ : Equiv.Perm (Fin (r + 1)))
    (halt : AlternatingSigns fun j : Fin (r + 1) ↦ w j * V.omitRowDet j) :
    AlternatingSigns fun j : Fin (r + 1) ↦ w (σ j) * (V.submatrix σ id).omitRowDet j := by
  obtain ⟨c, hc, hsign⟩ := (alternatingSigns_def _).mp halt
  set s : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hs_pm : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  rw [alternatingSigns_def]
  refine ⟨s * c, ?_, fun j ↦ ?_⟩
  · rcases hs_pm with h1 | h1 <;> rcases hc with h2 | h2 <;> simp [h1, h2]
  · rw [omitRowDet_submatrix_perm]
    have hrew : w (σ j) * (s * (-1 : ℝ) ^ ((j : ℕ) + (σ j : ℕ)) * V.omitRowDet (σ j)) =
        s * (-1 : ℝ) ^ ((j : ℕ) + (σ j : ℕ)) * (w (σ j) * V.omitRowDet (σ j)) := by ring
    rw [hrew, real_sign_mul, real_sign_mul, real_sign_eq_self_of_pm hs_pm,
      real_sign_neg_one_pow, hsign (σ j)]
    calc s * (-1 : ℝ) ^ ((j : ℕ) + (σ j : ℕ)) * (c * (-1 : ℝ) ^ (σ j : ℕ))
        = (s * c) * ((-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (σ j : ℕ) * (-1 : ℝ) ^ (σ j : ℕ))) := by
            rw [pow_add]
            ring
      _ = s * c * (-1 : ℝ) ^ (j : ℕ) := by rw [neg_one_pow_mul_self, mul_one]

/-- Permuting the rows of `V` together with the entries of `w` preserves sign alternation of
`j ↦ w j * V.omitRowDet j`. -/
theorem alternatingSigns_mul_omitRowDet_perm {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (w : Fin (r + 1) → ℝ)
    (σ : Equiv.Perm (Fin (r + 1))) :
    AlternatingSigns (fun j : Fin (r + 1) ↦ w (σ j) * (V.submatrix σ id).omitRowDet j) ↔
      AlternatingSigns (fun j : Fin (r + 1) ↦ w j * V.omitRowDet j) := by
  constructor
  · intro h
    have hback := alternatingSigns_mul_omitRowDet_perm_of (V.submatrix σ id) (w ∘ σ) σ.symm h
    have hsub : (V.submatrix σ id).submatrix σ.symm id = V := by
      ext a b
      simp
    simpa [Function.comp_apply, hsub] using hback
  · exact alternatingSigns_mul_omitRowDet_perm_of V w σ

/-- Swapping two adjacent rows `i.castSucc` and `i.succ` of `V` together with the corresponding
entries of `w` preserves sign alternation. -/
theorem alternatingSigns_mul_omitRowDet_swap_adj {r : ℕ}
    (V : Matrix (Fin (r + 1)) (Fin r) ℝ) (w : Fin (r + 1) → ℝ) (i : Fin r) :
    AlternatingSigns
        (fun j : Fin (r + 1) ↦
          w (Equiv.swap i.castSucc i.succ j) *
            (V.submatrix (Equiv.swap i.castSucc i.succ) id).omitRowDet j) ↔
      AlternatingSigns (fun j : Fin (r + 1) ↦ w j * V.omitRowDet j) :=
  alternatingSigns_mul_omitRowDet_perm V w (Equiv.swap i.castSucc i.succ)

/-- Sorting an injective row selection `f : Fin (r + 1) → Fin n` into strictly increasing order
preserves its range and determinant-weighted sign alternation. -/
theorem exists_strictMono_alternatingSigns_of_injective {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} {w : Fin n → ℝ}
    {f : Fin (r + 1) → Fin n} (hf : Function.Injective f)
    (halt : AlternatingSigns fun k : Fin (r + 1) ↦ w (f k) * (V.submatrix f id).omitRowDet k) :
    ∃ J : Fin (r + 1) → Fin n,
      StrictMono J ∧
      Set.range J = Set.range f ∧
      AlternatingSigns fun k : Fin (r + 1) ↦ w (J k) * (V.submatrix J id).omitRowDet k := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hScard : S.card = r + 1 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let emb : Fin (r + 1) ↪o Fin n := S.orderEmbOfFin hScard
  let g : Fin (r + 1) → Fin (r + 1) :=
    fun k ↦ (S.orderIsoOfFin hScard).symm ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have h1 := congr_arg (fun x ↦ (S.orderIsoOfFin hScard x).1) hab
    simp only [g, OrderIso.apply_symm_apply] at h1
    exact hf h1
  let e : Equiv.Perm (Fin (r + 1)) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  have he_eq : ∀ k : Fin (r + 1), emb (e k) = f k := by
    intro k
    have h1 : emb (e k) = (S.orderIsoOfFin hScard (g k)).1 := rfl
    rw [h1]
    simp [g]
  have hσ_eq : ∀ k : Fin (r + 1), f (e.symm k) = emb k := by
    intro k
    simpa using (he_eq (e.symm k)).symm
  have hsub : V.submatrix (emb : Fin (r + 1) → Fin n) id =
      (V.submatrix f id).submatrix e.symm id := by
    ext a b
    simp [hσ_eq]
  have hrange : Set.range (emb : Fin (r + 1) → Fin n) = Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    ext x
    simp [S]
  refine ⟨emb, emb.strictMono, hrange, ?_⟩
  have hperm := (alternatingSigns_mul_omitRowDet_perm (V.submatrix f id) (w ∘ f) e.symm).mpr halt
  simpa [Function.comp_apply, hσ_eq, hsub] using hperm

/-- Strictly increasing row-replacement corollary: given a Chebyshev matrix `V`, a strictly
increasing `(r + 1)`-tuple `J` with alternating `k ↦ w (J k) * (V.submatrix J id).omitRowDet k`,
and an index `j₀ ∉ Set.range J` with `w j₀ ≠ 0`, there exists a strictly increasing
`(r + 1)`-tuple `J'` containing `j₀`, with `Set.range J' ⊆ insert j₀ (Set.range J)`, that
preserves sign alternation. -/
theorem exists_strictMono_replace_alternatingSigns {n r : ℕ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsChebyshev)
    {w : Fin n → ℝ} {J : Fin (r + 1) → Fin n} (hJ : StrictMono J)
    {j₀ : Fin n} (hj₀ : j₀ ∉ Set.range J) (hw₀ : w j₀ ≠ 0)
    (halt : AlternatingSigns fun k : Fin (r + 1) ↦ w (J k) * (V.submatrix J id).omitRowDet k) :
    ∃ J' : Fin (r + 1) → Fin n,
      StrictMono J' ∧
      j₀ ∈ Set.range J' ∧
      Set.range J' ⊆ insert j₀ (Set.range J) ∧
      AlternatingSigns fun k : Fin (r + 1) ↦ w (J' k) * (V.submatrix J' id).omitRowDet k := by
  let Vhat : Matrix (Fin (r + 1)) (Fin r) ℝ := V.submatrix J id
  let g : Fin (r + 2) → Fin n := Fin.snoc J j₀
  have hg_inj : Function.Injective g := by
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
      intro hab
    · rfl
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨b', hab.symm⟩ hj₀
    · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact absurd ⟨a', hab⟩ hj₀
    · simp only [g, Fin.snoc_castSucc] at hab
      exact congr_arg Fin.castSucc (hJ.injective hab)
  have hsnoc_eq : snocRow Vhat (V j₀) = V.submatrix (⟨g, hg_inj⟩ : Fin (r + 2) ↪ Fin n) id := by
    ext a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> simp [g, Vhat]
  have hsnoc_cheb : (snocRow Vhat (V j₀)).IsChebyshev := by
    rw [hsnoc_eq]
    exact hV.submatrix_rows ⟨g, hg_inj⟩ ⟨Fin.castLEEmb (by omega)⟩
  have hwhat_ne : ∀ k : Fin (r + 1), w (J k) ≠ 0 := fun k hk ↦ by
    have h0 := halt.ne_zero k
    simp [hk] at h0
  obtain ⟨k, hk_alt⟩ := interchange_sign_alternate hsnoc_cheb hwhat_ne hw₀ halt
  let f : Fin (r + 1) → Fin n := Function.update J k j₀
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = k <;> by_cases hb : b = k
    · exact ha.trans hb.symm
    · simp only [f, ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd ⟨b, hab.symm⟩ hj₀
    · simp only [f, hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd ⟨a, hab⟩ hj₀
    · simp only [f, Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hJ.injective hab
  have hwf : ∀ t : Fin (r + 1), w (f t) = Function.update (w ∘ J) k (w j₀) t := by
    intro t
    by_cases ht : t = k
    · subst ht; simp [f]
    · simp [f, ht]
  have hVf : V.submatrix f id = Vhat.updateRow k (V j₀) := by
    ext t c
    by_cases ht : t = k
    · subst ht; simp [f, Vhat]
    · simp [f, Vhat, ht]
  have hf_alt : AlternatingSigns fun t : Fin (r + 1) ↦
      w (f t) * (V.submatrix f id).omitRowDet t := by
    have hfun : (fun t : Fin (r + 1) ↦ w (f t) * (V.submatrix f id).omitRowDet t) =
        (fun t : Fin (r + 1) ↦
          Function.update (w ∘ J) k (w j₀) t * (Vhat.updateRow k (V j₀)).omitRowDet t) := by
      funext t
      rw [hwf t, hVf]
    rw [hfun]
    exact hk_alt
  obtain ⟨J', hJ'_mono, hJ'_range, hJ'_alt⟩ :=
    exists_strictMono_alternatingSigns_of_injective hf_inj hf_alt
  refine ⟨J', hJ'_mono, ?_, ?_, hJ'_alt⟩
  · rw [hJ'_range]
    exact ⟨k, by simp [f]⟩
  · rw [hJ'_range]
    rintro x ⟨t, rfl⟩
    by_cases ht : t = k
    · subst ht
      simp [f]
    · exact Set.mem_insert_of_mem j₀ ⟨t, by simp [f, ht]⟩

end Papers.arxiv_2410_05247
