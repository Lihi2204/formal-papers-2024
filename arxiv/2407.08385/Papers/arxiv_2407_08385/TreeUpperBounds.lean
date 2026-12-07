module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.Defs
import Papers.arxiv_2407_08385.SpanProgram

/-!
# Approximate-Degree Upper Bounds for Recursive Majority and Alternating AND-OR Trees

Using the decomposed complex span-program bound from `SpanProgram.lean`, this module proves
unconditionally under standard Lean axioms:

* **Corollary 3.4 upper bound (`lem: approximate degree of recMaj`)**:
  `adeg_{1/3}(Maj_3^d) ≤ 288 * 2^d`.
* **Corollary 3.6 upper bound (`lem: approximate degree of and-or formula`)**:
  `adeg_{1/3}((AND_2 ∘ OR_2)^d) ≤ 288 * 2^d`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Function Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal Matrix ComplexOrder

attribute [local instance] DecompSpanProgram.fR DecompSpanProgram.fC
  DecompSpanProgram.dR DecompSpanProgram.dC

/-! ### Span programs for `Maj_3^d` and `(AND_2 ∘ OR_2)^d` (Corollaries 3.4 & 3.6 UBs) -/

/-- Primitive cube root of unity `ω = -1/2 + (√3 / 2) i`. -/
private noncomputable def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega3_sq : omega3 ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [omega3, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega3_sq]
  apply Complex.ext <;> simp [omega3, Complex.mul_re, Complex.mul_im] <;> nlinarith

private lemma norm_omega3_pow (j : Fin 3) : ‖omega3 ^ j.1‖ = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : ‖omega3‖ = 1 := by
    have hsq1 : ‖omega3‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [omega3]; nlinarith
    nlinarith [norm_nonneg omega3]
  rw [norm_pow, h1, one_pow]

private lemma star_omega3_pow (j : Fin 3) :
    (starRingEnd ℂ) (omega3 ^ j.1) = omega3 ^ ((3 - j.1) % 3) := by
  fin_cases j
  · simp
  · change (starRingEnd ℂ) (omega3 ^ 1) = omega3 ^ 2
    rw [pow_one, omega3_sq]
    apply Complex.ext <;> simp [omega3]
  · change (starRingEnd ℂ) (omega3 ^ 2) = omega3 ^ 1
    rw [pow_one, omega3_sq]
    apply Complex.ext <;> simp [omega3]

private lemma norm_omega3_pow_sub (j k : Fin 3) (hne : j ≠ k) :
    ‖omega3 ^ j.1 - omega3 ^ k.1‖ = Real.sqrt 3 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h01 : ‖(1 : ℂ) - omega3‖ ^ 2 = 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [omega3]; nlinarith
  have h02 : ‖(1 : ℂ) - omega3 ^ 2‖ ^ 2 = 3 := by
    rw [omega3_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have h12 : ‖omega3 - omega3 ^ 2‖ ^ 2 = 3 := by
    rw [omega3_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [omega3]
  have hsq_eq : ‖omega3 ^ j.1 - omega3 ^ k.1‖ ^ 2 = 3 := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hne
    · simpa using h01
    · simpa using h02
    · simpa [norm_sub_rev] using h01
    · exact absurd rfl hne
    · simpa using h12
    · simpa [norm_sub_rev] using h02
    · simpa [norm_sub_rev] using h12
    · exact absurd rfl hne
  rw [← Real.sqrt_sq (norm_nonneg _), hsq_eq]

/-- Reindexing coordinates by an equivalence preserves `lowDegree`. -/
private lemma lowDegree_comp_equiv {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    {p : BitString n₁ → ℝ} {d : ℕ} (hp : p ∈ lowDegree ℝ (Fin n₁) d) :
    (fun x : BitString n₂ => p (x ∘ e)) ∈ lowDegree ℝ (Fin n₂) d := by
  induction hp using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨T, hT, rfl⟩ := hm
    have hcard : #(T.image e) ≤ d := card_image_le.trans hT
    convert monomial_mem_lowDegree (R := ℝ) hcard using 1
    funext x; simp only [BitString.monomial]
    rw [prod_image fun a _ b _ hab => e.injective hab]
    rfl
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul _ _ _ ih => exact Submodule.smul_mem _ _ ih

/-- Left-outer unfolding of `recBool`: `recBool h (d + 1) x = (h ∘ h^d)(x ∘ finCongr ...)`. -/
private lemma recBool_succ_eq_boolComp_outer {t : ℕ} (h : BooleanFunction t) (d : ℕ)
    (x : BitString (t ^ (d + 1))) :
    recBool h (d + 1) x =
      boolComp h (recBool h d) (x ∘ finCongr (pow_succ' t d).symm) := by
  induction d with
  | zero =>
    change h (splitBlock (x : BitString (t ^ 0 * t)) ⟨0, Nat.one_pos⟩) =
      h fun i => splitBlock (x ∘ finCongr (pow_succ' t 0).symm) i ⟨0, Nat.one_pos⟩
    congr 1; funext i
    change x (finProdFinEquiv (⟨0, Nat.one_pos⟩, i)) =
      x (finCongr (pow_succ' t 0).symm (finProdFinEquiv (i, ⟨0, Nat.one_pos⟩)))
    congr 1; ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
    simp
  | succ d ih =>
    change recBool h (d + 1) (fun i => h (splitBlock x i)) = _
    rw [ih (fun i => h (splitBlock x i))]
    simp only [boolComp_apply, recBool_succ]
    congr 1; funext a; congr 1; funext b
    change h (splitBlock x (finCongr (pow_succ' t d).symm (finProdFinEquiv (a, b)))) = _
    congr 1; funext l
    change x (finProdFinEquiv (finCongr (pow_succ' t d).symm (finProdFinEquiv (a, b)), l)) =
      x (finCongr (pow_succ' t (d + 1)).symm (finProdFinEquiv (a, finProdFinEquiv (b, l))))
    congr 1; ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, pow_succ]
    ring

/-- Base `DecompSpanProgram` for the 1-bit identity function `x ↦ x 0`, with `M ≥ 1` and
`W₁ = W₀ = 1`. -/
private noncomputable def spanProgramId {M : ℝ} (hM : 1 ≤ M) :
    DecompSpanProgram 1 (fun x : BitString 1 => x 0) where
  R := Unit
  C := Unit
  r₀ := ()
  B₁ x := Matrix.of fun _ _ => bitVal ℂ (x 0)
  B₂ _ := 0
  B₂_r₀ _ _ := rfl
  deg₁_re _ _ := by
    simp only [Matrix.of_apply]
    have : (fun x : BitString 1 => (bitVal ℂ (x 0)).re) = fun x => bitVal ℝ (x 0) := by
      funext x; cases x 0 <;> simp
    rw [this]; exact bitVal_mem_lowDegree 0
  deg₁_im _ _ := by
    simp only [Matrix.of_apply]
    have : (fun x : BitString 1 => (bitVal ℂ (x 0)).im) = fun _ => 0 := by
      funext x; cases x 0 <;> simp
    rw [this]; exact const_mem_lowDegree 1 0
  deg₂_re _ _ := const_mem_lowDegree 1 0
  deg₂_im _ _ := const_mem_lowDegree 1 0
  M := M
  M_ge := hM
  opNorm₁ x v := by
    simp only [Fintype.sum_unique, Matrix.mulVec, dotProduct, Matrix.of_apply, norm_mul]
    have hbit : ‖bitVal ℂ (x 0)‖ ≤ 1 := by cases x 0 <;> simp
    have hsq : ‖bitVal ℂ (x 0)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (bitVal ℂ (x 0))]
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg ‖v ()‖, hsq, hM2]
  opNorm₂ _ v := by
    simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  W₁ := 1
  W₀ := 1
  W₁_ge := le_rfl
  W₀_ge := le_rfl
  complete x hx := ⟨fun _ => 1, by
    funext i; cases i
    rw [add_zero]
    simp [Matrix.mulVec, dotProduct, hx], by simp⟩
  sound x hx := ⟨fun _ => 1, by
    funext j; cases j
    rw [add_zero]
    simp [Matrix.mulVec, dotProduct, hx], rfl, by simp⟩

/-- Inductive `Maj_3` dual-composition step for `DecompSpanProgram` with `M = 1`:
given a program for `g` of sizes `(W₁, W₀)`, produces a program for `!(Maj_3 ∘ g)` with
`M = 1`, `W₁' = 2 * W₀`, and `W₀' = 2 + 2 * W₁`. -/
private noncomputable def spanProgramNotMaj3Step {m : ℕ} {g : BooleanFunction m}
    (S : DecompSpanProgram m g) (hM : S.M = 1) :
    DecompSpanProgram (3 * m) (fun x => !boolComp maj3 g x) := by
  classical
  let G : Matrix (Fin 2) (Fin 3) ℂ := fun a j =>
    ((1 / Real.sqrt 3 : ℝ) : ℂ) * (if a = 0 then 1 else omega3 ^ j.1)
  have hG_norm (v : Fin 3 → ℂ) : ∑ a : Fin 2, ‖(G *ᵥ v) a‖ ^ 2 ≤ ∑ j : Fin 3, ‖v j‖ ^ 2 := by
    have hsqrt3 : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let third : ℂ := v 0 + omega3 ^ 2 * v 1 + omega3 * v 2
    have hid : ∑ j : Fin 3, ‖v j‖ ^ 2 - ∑ a : Fin 2, ‖(G *ᵥ v) a‖ ^ 2 =
        (1 / 3 : ℝ) * ‖third‖ ^ 2 := by
      have h0 : ‖(G *ᵥ v) 0‖ ^ 2 = (1 / 3 : ℝ) * ‖v 0 + v 1 + v 2‖ ^ 2 := by
        have hv : (G *ᵥ v) 0 = ((1 / Real.sqrt 3 : ℝ) : ℂ) * (v 0 + v 1 + v 2) := by
          simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          mul_pow, hsqrt3]
      have h1 : ‖(G *ᵥ v) 1‖ ^ 2 =
          (1 / 3 : ℝ) * ‖v 0 + omega3 * v 1 + omega3 ^ 2 * v 2‖ ^ 2 := by
        have hv : (G *ᵥ v) 1 = ((1 / Real.sqrt 3 : ℝ) : ℂ) *
            (v 0 + omega3 * v 1 + omega3 ^ 2 * v 2) := by
          simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
        rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          mul_pow, hsqrt3]
      rw [Fin.sum_univ_two, Fin.sum_univ_three, h0, h1]
      have hparseval3 :
          ‖v 0 + v 1 + v 2‖ ^ 2 + ‖v 0 + omega3 * v 1 + omega3 ^ 2 * v 2‖ ^ 2 +
            ‖v 0 + omega3 ^ 2 * v 1 + omega3 * v 2‖ ^ 2 =
          3 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
        simp_rw [← Complex.normSq_eq_norm_sq, omega3_sq]
        simp only [Complex.normSq_apply, omega3, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
        ring_nf
        rw [Real.sq_sqrt (by norm_num)]
        ring
      dsimp only [third]; linarith
    have : 0 ≤ (1 / 3 : ℝ) * ‖third‖ ^ 2 := by positivity
    linarith
  let B₁' (x : BitString (3 * m)) : Matrix (Fin 2 ⊕ (Fin 3 × S.C)) (Fin 3 × S.R) ℂ :=
    fun row col =>
      match row with
      | Sum.inl a => if col.2 = S.r₀ then G a col.1 else 0
      | Sum.inr (j, c) => if col.1 = j then (S.B₂ (splitBlock x j))ᴴ c col.2 else 0
  let B₂' (x : BitString (3 * m)) : Matrix (Fin 2 ⊕ (Fin 3 × S.C)) (Fin 3 × S.R) ℂ :=
    fun row col =>
      match row with
      | Sum.inl _ => 0
      | Sum.inr (j, c) => if col.1 = j then (S.B₁ (splitBlock x j))ᴴ c col.2 else 0
  have hblk_deg {q : BitString m → ℝ} (hq : q ∈ lowDegree ℝ (Fin m) 1) (j : Fin 3) :
      (fun x : BitString (3 * m) => q (splitBlock x j)) ∈ lowDegree ℝ (Fin (3 * m)) 1 := by
    induction hq using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨T, hT, rfl⟩ := h
      have hcard : #(T.image fun l => finProdFinEquiv (j, l)) ≤ 1 := card_image_le.trans hT
      convert monomial_mem_lowDegree (R := ℝ) hcard using 1
      funext x
      simp only [BitString.monomial]
      rw [prod_image fun l₁ _ l₂ _ hl => congrArg Prod.snd (finProdFinEquiv.injective hl)]
      rfl
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul _ _ _ ih => exact Submodule.smul_mem _ _ ih
  exact
    { R := Fin 2 ⊕ (Fin 3 × S.C)
      C := Fin 3 × S.R
      r₀ := Sum.inl 0
      B₁ := B₁'
      B₂ := B₂'
      B₂_r₀ := fun _ _ => rfl
      deg₁_re := fun row col => by
        rcases row with a | ⟨j, c⟩
        · dsimp only [B₁']
          exact const_mem_lowDegree 1 _
        · by_cases hj : col.1 = j
          · simp only [B₁', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_re]
            exact hblk_deg (S.deg₂_re col.2 c) j
          · simp only [B₁', hj, ↓reduceIte, Complex.zero_re]; exact const_mem_lowDegree 1 0
      deg₁_im := fun row col => by
        rcases row with a | ⟨j, c⟩
        · dsimp only [B₁']
          exact const_mem_lowDegree 1 _
        · by_cases hj : col.1 = j
          · simp only [B₁', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_im]
            exact Submodule.neg_mem _ (hblk_deg (S.deg₂_im col.2 c) j)
          · simp only [B₁', hj, ↓reduceIte, Complex.zero_im]; exact const_mem_lowDegree 1 0
      deg₂_re := fun row col => by
        rcases row with a | ⟨j, c⟩
        · exact const_mem_lowDegree 1 0
        · by_cases hj : col.1 = j
          · simp only [B₂', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_re]
            exact hblk_deg (S.deg₁_re col.2 c) j
          · simp only [B₂', hj, ↓reduceIte, Complex.zero_re]; exact const_mem_lowDegree 1 0
      deg₂_im := fun row col => by
        rcases row with a | ⟨j, c⟩
        · exact const_mem_lowDegree 1 0
        · by_cases hj : col.1 = j
          · simp only [B₂', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_im]
            exact Submodule.neg_mem _ (hblk_deg (S.deg₁_im col.2 c) j)
          · simp only [B₂', hj, ↓reduceIte, Complex.zero_im]; exact const_mem_lowDegree 1 0
      M := 1
      M_ge := le_rfl
      opNorm₁ := fun x v => by
        rw [one_pow, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have htop (a : Fin 2) : (B₁' x *ᵥ v) (Sum.inl a) = (G *ᵥ fun j => v (j, S.r₀)) a := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_eq_single S.r₀]
          · simp [B₁']
          · intro r _ hr; simp [B₁', hr]
          · simp
        have hbot (j : Fin 3) (c : S.C) :
            (B₁' x *ᵥ v) (Sum.inr (j, c)) =
              ((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => if r = S.r₀ then 0 else v (j, r)) c := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
          rw [sum_eq_single j]
          · refine sum_congr rfl fun r _ => ?_
            by_cases hr : r = S.r₀
            · subst hr; simp [B₁', Matrix.conjTranspose_apply, S.B₂_r₀]
            · simp [B₁', hr]
          · intro j' _ hj'; simp [B₁', hj']
          · simp
        simp_rw [htop, hbot]
        have h1 : ∑ a : Fin 2, ‖(G *ᵥ fun j => v (j, S.r₀)) a‖ ^ 2 ≤
            ∑ j : Fin 3, ‖v (j, S.r₀)‖ ^ 2 := hG_norm _
        have h2 (j : Fin 3) :
            ∑ c : S.C, ‖((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r =>
              if r = S.r₀ then 0 else v (j, r)) c‖ ^ 2 ≤
            ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2 := by
          have hb := conjTranspose_opNorm_le (S.B₂ (splitBlock x j)) zero_le_one
            (fun u => by simpa [hM] using S.opNorm₂ (splitBlock x j) u)
            (fun r => if r = S.r₀ then 0 else v (j, r))
          rw [one_pow, one_mul] at hb
          refine hb.trans_eq ?_
          rw [← add_sum_erase univ _ (mem_univ S.r₀)]
          simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add]
          exact sum_congr rfl fun r hr => by simp [(mem_erase.1 hr).1]
        have hsum2 : ∑ j : Fin 3, ∑ c : S.C,
            ‖((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => if r = S.r₀ then 0 else v (j, r)) c‖ ^ 2 ≤
            ∑ j : Fin 3, ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2 := sum_le_sum fun j _ => h2 j
        have htot : ∑ j : Fin 3, (‖v (j, S.r₀)‖ ^ 2 + ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2) =
            ∑ j : Fin 3, ∑ r : S.R, ‖v (j, r)‖ ^ 2 :=
          sum_congr rfl fun j _ => add_sum_erase univ (fun r => ‖v (j, r)‖ ^ 2) (mem_univ S.r₀)
        rw [sum_add_distrib] at htot
        linarith
      opNorm₂ := fun x v => by
        rw [one_pow, one_mul, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have htop (a : Fin 2) : (B₂' x *ᵥ v) (Sum.inl a) = 0 := by
          simp [Matrix.mulVec, dotProduct, B₂']
        have hbot (j : Fin 3) (c : S.C) :
            (B₂' x *ᵥ v) (Sum.inr (j, c)) =
              ((S.B₁ (splitBlock x j))ᴴ *ᵥ fun r => v (j, r)) c := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
          rw [sum_eq_single j]
          · simp [B₂']
          · intro j' _ hj'; simp [B₂', hj']
          · simp
        simp_rw [htop, hbot]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sum_const_zero, zero_add]
        refine sum_le_sum fun j _ => ?_
        have hb := conjTranspose_opNorm_le (S.B₁ (splitBlock x j)) zero_le_one
          (fun u => by simpa [hM] using S.opNorm₁ (splitBlock x j) u) (fun r => v (j, r))
        simpa using hb
      W₁ := 2 * S.W₀
      W₀ := 2 + 2 * S.W₁
      W₁_ge := by linarith [S.W₀_ge]
      W₀_ge := by linarith [S.W₁_ge]
      complete := fun x hx => by
        have hmaj : maj3 (fun j => g (splitBlock x j)) = false := by
          simpa [boolComp_apply] using hx
        have hex2 : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
            g (splitBlock x j₁) = false ∧ g (splitBlock x j₂) = false := by
          cases h0 : g (splitBlock x 0) <;> cases h1 : g (splitBlock x 1) <;>
            cases h2 : g (splitBlock x 2)
          · exact ⟨0, 1, by decide, h0, h1⟩
          · exact ⟨0, 1, by decide, h0, h1⟩
          · exact ⟨0, 2, by decide, h0, h2⟩
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = true := by
              have hf : (fun j => g (splitBlock x j)) = ![false, true, true] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exact ⟨1, 2, by decide, h1, h2⟩
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = true := by
              have hf : (fun j => g (splitBlock x j)) = ![true, false, true] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = true := by
              have hf : (fun j => g (splitBlock x j)) = ![true, true, false] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = true := by
              have hf : (fun j => g (splitBlock x j)) = ![true, true, true] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
        obtain ⟨j₁, j₂, hne, hg1, hg2⟩ := hex2
        obtain ⟨w₁, hw1_ker, hw1_0, hw1_norm⟩ := S.sound (splitBlock x j₁) hg1
        obtain ⟨w₂, hw2_ker, hw2_0, hw2_norm⟩ := S.sound (splitBlock x j₂) hg2
        set den : ℂ := omega3 ^ j₁.1 - omega3 ^ j₂.1
        have hden_norm : ‖den‖ = Real.sqrt 3 := norm_omega3_pow_sub j₁ j₂ hne
        have hden_ne : den ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hden_norm
          exact (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne hden_norm
        set c₁ : ℂ := -((Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ j₂.1 / den
        set c₂ : ℂ := ((Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ j₁.1 / den
        have hc1_norm : ‖c₁‖ = 1 := by
          dsimp only [c₁]
          rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.2 (by norm_num)), norm_omega3_pow, mul_one, hden_norm,
            div_self (Real.sqrt_pos.2 (by norm_num)).ne']
        have hc2_norm : ‖c₂‖ = 1 := by
          dsimp only [c₂]
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.sqrt_pos.2 (by norm_num)), norm_omega3_pow, mul_one, hden_norm,
            div_self (Real.sqrt_pos.2 (by norm_num)).ne']
        have hc_sum : c₁ + c₂ = (Real.sqrt 3 : ℂ) := by
          dsimp only [c₁, c₂]
          rw [← add_div, div_eq_iff hden_ne]
          dsimp only [den]; ring
        have hc_orth : c₁ * omega3 ^ j₁.1 + c₂ * omega3 ^ j₂.1 = 0 := by
          dsimp only [c₁, c₂]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
          left; ring
        let v : Fin 3 × S.R → ℂ := fun p =>
          if p.1 = j₁ then c₁ * w₁ p.2 else if p.1 = j₂ then c₂ * w₂ p.2 else 0
        refine ⟨v, ?_, ?_⟩
        · funext row
          rcases row with a | ⟨j, c⟩
          · have htop : ((B₁' x + B₂' x) *ᵥ v) (Sum.inl a) =
                G a j₁ * (c₁ * w₁ S.r₀) + G a j₂ * (c₂ * w₂ S.r₀) := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
              have hinner (j : Fin 3) :
                  ∑ r : S.R, (B₁' x + B₂' x) (Sum.inl a) (j, r) * v (j, r) =
                    G a j * v (j, S.r₀) := by
                rw [sum_eq_single S.r₀]
                · rw [Matrix.add_apply]; simp [B₁', B₂']
                · intro r _ hr; rw [Matrix.add_apply]; simp [B₁', B₂', hr]
                · simp
              simp_rw [hinner]
              have h3 (j : Fin 3) (h1 : j ≠ j₁) (h2 : j ≠ j₂) : G a j * v (j, S.r₀) = 0 := by
                simp [v, h1, h2]
              have hsum2 : ∑ j : Fin 3, G a j * v (j, S.r₀) =
                  G a j₁ * v (j₁, S.r₀) + G a j₂ * v (j₂, S.r₀) := by
                rw [← sum_subset (s₁ := {j₁, j₂}) (subset_univ _) fun j _ hj => by
                  simp only [mem_insert, mem_singleton, not_or] at hj; exact h3 j hj.1 hj.2]
                rw [sum_pair hne]
              rw [hsum2]; simp [v, hne.symm]
            rw [htop, hw1_0, hw2_0, mul_one, mul_one]
            fin_cases a
            · change G 0 j₁ * c₁ + G 0 j₂ * c₂ =
                Pi.single (M := fun _ => ℂ)
                  (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 3 × S.C)) 1 (Sum.inl 0)
              simp only [G, ↓reduceIte, mul_one, Pi.single_eq_same]
              rw [← mul_add, hc_sum]
              have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
              push_cast; field_simp [hne3]
            · change G 1 j₁ * c₁ + G 1 j₂ * c₂ =
                Pi.single (M := fun _ => ℂ)
                  (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (Fin 3 × S.C)) 1 (Sum.inl 1)
              have hne01 : (Sum.inl (1 : Fin 2) : Fin 2 ⊕ (Fin 3 × S.C)) ≠ Sum.inl 0 := by simp
              rw [Pi.single_eq_of_ne hne01]
              have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
              simp only [G, h1ne0, ↓reduceIte]
              calc ((1 / Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ j₁.1 * c₁ +
                    ((1 / Real.sqrt 3 : ℝ) : ℂ) * omega3 ^ j₂.1 * c₂
                  = ((1 / Real.sqrt 3 : ℝ) : ℂ) *
                      (c₁ * omega3 ^ j₁.1 + c₂ * omega3 ^ j₂.1) := by ring
                _ = 0 := by rw [hc_orth, mul_zero]
          · rw [Pi.single_eq_of_ne (Sum.inr_ne_inl)]
            have hbot : ((B₁' x + B₂' x) *ᵥ v) (Sum.inr (j, c)) =
                ((S.B₁ (splitBlock x j) + S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => v (j, r)) c := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
              rw [sum_eq_single j]
              · refine sum_congr rfl fun r _ => ?_
                rw [Matrix.add_apply, Matrix.conjTranspose_add, Matrix.add_apply]
                simp only [B₁', B₂', ↓reduceIte]
                ring
              · intro j' _ hj'
                refine sum_eq_zero fun r _ => ?_
                rw [Matrix.add_apply]; simp [B₁', B₂', hj']
              · simp
            rw [hbot]
            by_cases h1 : j = j₁
            · subst h1
              have hv : (fun r => v (j, r)) = c₁ • w₁ := by funext r; simp [v]
              rw [hv, Matrix.mulVec_smul, hw1_ker, smul_zero, Pi.zero_apply]
            · by_cases h2 : j = j₂
              · subst h2
                have hv : (fun r => v (j, r)) = c₂ • w₂ := by funext r; simp [v, h1]
                rw [hv, Matrix.mulVec_smul, hw2_ker, smul_zero, Pi.zero_apply]
              · have hv : (fun r => v (j, r)) = 0 := by funext r; simp [v, h1, h2]
                rw [hv, Matrix.mulVec_zero, Pi.zero_apply]
        · rw [Fintype.sum_prod_type]
          have hsum2 : ∑ j : Fin 3, ∑ r : S.R, ‖v (j, r)‖ ^ 2 =
              (∑ r : S.R, ‖v (j₁, r)‖ ^ 2) + (∑ r : S.R, ‖v (j₂, r)‖ ^ 2) := by
            rw [← sum_subset (s₁ := {j₁, j₂}) (subset_univ _) fun j _ hj => by
              simp only [mem_insert, mem_singleton, not_or] at hj
              simp [v, hj.1, hj.2]]
            rw [sum_pair hne]
          rw [hsum2]
          have h1 : ∑ r : S.R, ‖v (j₁, r)‖ ^ 2 ≤ S.W₀ := by
            have : ∑ r : S.R, ‖v (j₁, r)‖ ^ 2 = ∑ r : S.R, ‖w₁ r‖ ^ 2 := by
              refine sum_congr rfl fun r _ => by simp [v, hc1_norm]
            rw [this]; exact hw1_norm
          have h2 : ∑ r : S.R, ‖v (j₂, r)‖ ^ 2 ≤ S.W₀ := by
            have : ∑ r : S.R, ‖v (j₂, r)‖ ^ 2 = ∑ r : S.R, ‖w₂ r‖ ^ 2 := by
              refine sum_congr rfl fun r _ => by simp [v, hne.symm, hc2_norm]
            rw [this]; exact hw2_norm
          linarith
      sound := fun x hx => by
        have hmaj : maj3 (fun j => g (splitBlock x j)) = true := by
          simpa [boolComp_apply] using hx
        have hex2 : ∃ j₁ j₂ l : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ l ∧ j₂ ≠ l ∧
            g (splitBlock x j₁) = true ∧ g (splitBlock x j₂) = true := by
          cases h0 : g (splitBlock x 0) <;> cases h1 : g (splitBlock x 1) <;>
            cases h2 : g (splitBlock x 2)
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = false := by
              have hf : (fun j => g (splitBlock x j)) = ![false, false, false] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = false := by
              have hf : (fun j => g (splitBlock x j)) = ![false, false, true] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = false := by
              have hf : (fun j => g (splitBlock x j)) = ![false, true, false] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exact ⟨1, 2, 0, by decide, by decide, by decide, h1, h2⟩
          · exfalso
            have : maj3 (fun j => g (splitBlock x j)) = false := by
              have hf : (fun j => g (splitBlock x j)) = ![true, false, false] := by
                funext j; fin_cases j <;> simp [h0, h1, h2]
              rw [hf]; decide
            simp [hmaj] at this
          · exact ⟨0, 2, 1, by decide, by decide, by decide, h0, h2⟩
          · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩
          · exact ⟨0, 1, 2, by decide, by decide, by decide, h0, h1⟩
        obtain ⟨j₁, j₂, l, h12, h1l, h2l, hg1, hg2⟩ := hex2
        obtain ⟨v₁, hv1_eq, hv1_norm⟩ := S.complete (splitBlock x j₁) hg1
        obtain ⟨v₂, hv2_eq, hv2_norm⟩ := S.complete (splitBlock x j₂) hg2
        set γ : ℂ := -omega3 ^ l.1
        have hγ_norm : ‖γ‖ = 1 := by simp only [γ, norm_neg, norm_omega3_pow]
        let a_top : Fin 2 → ℂ := ![1, γ]
        have hGa (j : Fin 3) : (Gᴴ *ᵥ a_top) j =
            ((1 / Real.sqrt 3 : ℝ) : ℂ) *
              (1 - (starRingEnd ℂ) (omega3 ^ j.1) * omega3 ^ l.1) := by
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          simp only [Matrix.conjTranspose_apply]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [G, a_top, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, h10,
            star_mul', RCLike.star_def, Complex.conj_ofReal, map_one, γ]
          ring
        have hGal : (Gᴴ *ᵥ a_top) l = 0 := by
          rw [hGa l, star_omega3_pow l]
          have hpow : omega3 ^ ((3 - l.1) % 3) * omega3 ^ l.1 = 1 := by
            fin_cases l
            · simp
            · rw [← pow_add]; exact omega3_pow_three
            · rw [← pow_add]; exact omega3_pow_three
          rw [hpow, sub_self, mul_zero]
        have hGa_norm (j : Fin 3) (hjl : j ≠ l) : ‖(Gᴴ *ᵥ a_top) j‖ = 1 := by
          rw [hGa j, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 3)]
          have hfac : ‖1 - (starRingEnd ℂ) (omega3 ^ j.1) * omega3 ^ l.1‖ = Real.sqrt 3 := by
            have hmul :
                ‖omega3 ^ j.1‖ * ‖1 - (starRingEnd ℂ) (omega3 ^ j.1) * omega3 ^ l.1‖ =
                ‖omega3 ^ j.1 - omega3 ^ l.1‖ := by
              rw [← norm_mul, mul_sub, mul_one, ← mul_assoc, star_omega3_pow j]
              have h1 : omega3 ^ j.1 * omega3 ^ ((3 - j.1) % 3) = 1 := by
                fin_cases j
                · simp
                · rw [← pow_add]; exact omega3_pow_three
                · rw [← pow_add]; exact omega3_pow_three
              rw [h1, one_mul]
            rw [norm_omega3_pow j, one_mul] at hmul
            rw [hmul, norm_omega3_pow_sub j l hjl]
          rw [hfac, one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 (by norm_num)).ne']
        let w : Fin 2 ⊕ (Fin 3 × S.C) → ℂ := fun row =>
          match row with
          | Sum.inl a => a_top a
          | Sum.inr (j, c) =>
            if j = j₁ then -((Gᴴ *ᵥ a_top) j₁) * v₁ c
            else if j = j₂ then -((Gᴴ *ᵥ a_top) j₂) * v₂ c
            else 0
        refine ⟨w, ?_, by simp [w, a_top], ?_⟩
        · funext ⟨j, r⟩
          have hcol : ((B₁' x + B₂' x)ᴴ *ᵥ w) (j, r) =
              (if r = S.r₀ then (Gᴴ *ᵥ a_top) j else 0) +
              ((S.B₁ (splitBlock x j) + S.B₂ (splitBlock x j)) *ᵥ
                fun c => w (Sum.inr (j, c))) r := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
            congr 1
            · by_cases hr : r = S.r₀
              · subst hr
                simp only [↓reduceIte, Matrix.mulVec, dotProduct]
                refine sum_congr rfl fun a _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply]
                simp [B₁', B₂', w]
              · simp only [hr, ↓reduceIte]
                refine sum_eq_zero fun a _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply]
                simp [B₁', B₂', hr]
            · rw [Matrix.mulVec, dotProduct, sum_eq_single j]
              · refine sum_congr rfl fun c _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply]
                simp only [B₁', B₂', ↓reduceIte, Matrix.conjTranspose_apply, star_add, star_star]
                ring
              · intro j' _ hj'
                refine sum_eq_zero fun c _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply]
                simp [B₁', B₂', hj'.symm]
              · simp
          rw [hcol, Pi.zero_apply]
          by_cases h1 : j = j₁
          · subst h1
            have hwj : (fun c => w (Sum.inr (j, c))) = (-((Gᴴ *ᵥ a_top) j)) • v₁ := by
              funext c; simp [w]
            rw [hwj, Matrix.mulVec_smul, hv1_eq]
            by_cases hr : r = S.r₀
            · subst hr; simp
            · simp [hr]
          · by_cases h2 : j = j₂
            · subst h2
              have hwj : (fun c => w (Sum.inr (j, c))) = (-((Gᴴ *ᵥ a_top) j)) • v₂ := by
                funext c; simp [w, h1]
              rw [hwj, Matrix.mulVec_smul, hv2_eq]
              by_cases hr : r = S.r₀
              · subst hr; simp
              · simp [hr]
            · have hjl : j = l := by
                fin_cases j <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases l <;>
                  simp_all
              subst hjl
              have hwj : (fun c => w (Sum.inr (j, c))) = 0 := by funext c; simp [w, h1, h2]
              rw [hwj, Matrix.mulVec_zero, Pi.zero_apply, hGal]
              simp
        · rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
          have htop : ∑ a : Fin 2, ‖w (Sum.inl a)‖ ^ 2 = 2 := by
            rw [Fin.sum_univ_two]; simp [w, a_top, hγ_norm]; norm_num
          have hbot : ∑ j : Fin 3, ∑ c : S.C, ‖w (Sum.inr (j, c))‖ ^ 2 ≤ 2 * S.W₁ := by
            have hsum2 : ∑ j : Fin 3, ∑ c : S.C, ‖w (Sum.inr (j, c))‖ ^ 2 =
                (∑ c : S.C, ‖w (Sum.inr (j₁, c))‖ ^ 2) +
                (∑ c : S.C, ‖w (Sum.inr (j₂, c))‖ ^ 2) := by
              rw [← sum_subset (s₁ := {j₁, j₂}) (subset_univ _) fun j _ hj => by
                simp only [mem_insert, mem_singleton, not_or] at hj
                simp [w, hj.1, hj.2]]
              rw [sum_pair h12]
            rw [hsum2]
            have h1 : ∑ c : S.C, ‖w (Sum.inr (j₁, c))‖ ^ 2 ≤ S.W₁ := by
              have : ∑ c : S.C, ‖w (Sum.inr (j₁, c))‖ ^ 2 = ∑ c : S.C, ‖v₁ c‖ ^ 2 := by
                refine sum_congr rfl fun c _ => by simp [w, hGa_norm j₁ h1l]
              rw [this]; exact hv1_norm
            have h2 : ∑ c : S.C, ‖w (Sum.inr (j₂, c))‖ ^ 2 ≤ S.W₁ := by
              have : ∑ c : S.C, ‖w (Sum.inr (j₂, c))‖ ^ 2 = ∑ c : S.C, ‖v₂ c‖ ^ 2 := by
                refine sum_congr rfl fun c _ => by simp [w, h12.symm, hGa_norm j₂ h2l]
              rw [this]; exact hv2_norm
            linarith
          linarith }

/-- Self-duality of `Maj_3`: `!Maj_3(x) = Maj_3(!x)`. -/
private lemma maj3_not_eq (x : BitString 3) : (!maj3 x) = maj3 (fun i => !x i) := by
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]; cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- `DecompSpanProgram` for `recBool maj3 d` (up to output negation when `d` is odd) with
`M = 1` and `W₁, W₀ ≤ 3 * 2^d - 2`. -/
private theorem exists_spanProgram_recMaj (d : ℕ) :
    ∃ S : DecompSpanProgram (3 ^ d)
        (fun x => if Even d then recBool maj3 d x else !recBool maj3 d x),
      S.M = 1 ∧ S.W₁ ≤ 3 * (2 : ℝ) ^ d - 2 ∧ S.W₀ ≤ 3 * (2 : ℝ) ^ d - 2 := by
  induction d with
  | zero =>
    refine ⟨spanProgramId le_rfl, rfl, ?_, ?_⟩ <;> (simp [spanProgramId]; norm_num)
  | succ d ih =>
    obtain ⟨S, hM, hW1, hW0⟩ := ih
    let S' := spanProgramNotMaj3Step S hM
    let e : Fin (3 * 3 ^ d) ≃ Fin (3 ^ (d + 1)) := finCongr (pow_succ' 3 d).symm
    have hfn (x : BitString (3 ^ (d + 1))) :
        (!boolComp maj3 (fun y => if Even d then recBool maj3 d y else !recBool maj3 d y)
          (x ∘ e)) =
        (if Even (d + 1) then recBool maj3 (d + 1) x else !recBool maj3 (d + 1) x) := by
      rw [recBool_succ_eq_boolComp_outer maj3 d x]
      by_cases he : Even d
      · have hodd : ¬Even (d + 1) := by
          obtain ⟨k, hk⟩ := he; intro ⟨m, hm⟩; omega
        simp only [he, hodd, ↓reduceIte, e]
      · have hev : Even (d + 1) := by
          rw [Nat.even_add_one]; exact he
        simp only [he, hev, ↓reduceIte, boolComp_apply, e]
        rw [maj3_not_eq]
        simp
    let S'' : DecompSpanProgram (3 ^ (d + 1))
        (fun x => if Even (d + 1) then recBool maj3 (d + 1) x else !recBool maj3 (d + 1) x) :=
      { R := S'.R
        C := S'.C
        r₀ := S'.r₀
        B₁ := fun x => S'.B₁ (x ∘ e)
        B₂ := fun x => S'.B₂ (x ∘ e)
        B₂_r₀ := fun x j => S'.B₂_r₀ (x ∘ e) j
        deg₁_re := fun i j => lowDegree_comp_equiv e (S'.deg₁_re i j)
        deg₁_im := fun i j => lowDegree_comp_equiv e (S'.deg₁_im i j)
        deg₂_re := fun i j => lowDegree_comp_equiv e (S'.deg₂_re i j)
        deg₂_im := fun i j => lowDegree_comp_equiv e (S'.deg₂_im i j)
        M := 1
        M_ge := le_rfl
        opNorm₁ := fun x v => S'.opNorm₁ (x ∘ e) v
        opNorm₂ := fun x v => S'.opNorm₂ (x ∘ e) v
        W₁ := S'.W₁
        W₀ := S'.W₀
        W₁_ge := S'.W₁_ge
        W₀_ge := S'.W₀_ge
        complete := fun x hx => S'.complete (x ∘ e) (by rw [hfn x]; exact hx)
        sound := fun x hx => S'.sound (x ∘ e) (by rw [hfn x]; exact hx) }
    refine ⟨S'', rfl, ?_, ?_⟩
    · change 2 * S.W₀ ≤ 3 * (2 : ℝ) ^ (d + 1) - 2
      rw [pow_succ]; linarith
    · change 2 + 2 * S.W₁ ≤ 3 * (2 : ℝ) ^ (d + 1) - 2
      rw [pow_succ]; linarith

/-- The 2-bit NAND function `nand2(x₀, x₁) = ¬(x₀ ∧ x₁)`. -/
private def nand2 : BooleanFunction 2 := fun x => !(x 0 && x 1)

/-- Inductive `NAND_2` step for `DecompSpanProgram` with `M = √2`:
given a program for `g` of sizes `(W₁, W₀)`, produces a program for `nand2 ∘ g` with
`M = √2`, `W₁' = W₀`, and `W₀' = 1 + 2 * W₁`. -/
private noncomputable def spanProgramNand2Step {m : ℕ} {g : BooleanFunction m}
    (S : DecompSpanProgram m g) (hM : S.M = Real.sqrt 2) :
    DecompSpanProgram (2 * m) (boolComp nand2 g) := by
  classical
  let B₁' (x : BitString (2 * m)) : Matrix (Unit ⊕ (Fin 2 × S.C)) (Fin 2 × S.R) ℂ :=
    fun row col =>
      match row with
      | Sum.inl () => if col.2 = S.r₀ then 1 else 0
      | Sum.inr (j, c) => if col.1 = j then (S.B₂ (splitBlock x j))ᴴ c col.2 else 0
  let B₂' (x : BitString (2 * m)) : Matrix (Unit ⊕ (Fin 2 × S.C)) (Fin 2 × S.R) ℂ :=
    fun row col =>
      match row with
      | Sum.inl () => 0
      | Sum.inr (j, c) => if col.1 = j then (S.B₁ (splitBlock x j))ᴴ c col.2 else 0
  have hblk_deg {q : BitString m → ℝ} (hq : q ∈ lowDegree ℝ (Fin m) 1) (j : Fin 2) :
      (fun x : BitString (2 * m) => q (splitBlock x j)) ∈ lowDegree ℝ (Fin (2 * m)) 1 := by
    induction hq using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨T, hT, rfl⟩ := h
      have hcard : #(T.image fun l => finProdFinEquiv (j, l)) ≤ 1 := card_image_le.trans hT
      convert monomial_mem_lowDegree (R := ℝ) hcard using 1
      funext x
      simp only [BitString.monomial]
      rw [prod_image fun l₁ _ l₂ _ hl => congrArg Prod.snd (finProdFinEquiv.injective hl)]
      rfl
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
    | smul _ _ _ ih => exact Submodule.smul_mem _ _ ih
  exact
    { R := Unit ⊕ (Fin 2 × S.C)
      C := Fin 2 × S.R
      r₀ := Sum.inl ()
      B₁ := B₁'
      B₂ := B₂'
      B₂_r₀ := fun _ _ => rfl
      deg₁_re := fun row col => by
        rcases row with ⟨⟩ | ⟨j, c⟩
        · dsimp only [B₁']
          exact const_mem_lowDegree 1 _
        · by_cases hj : col.1 = j
          · simp only [B₁', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_re]
            exact hblk_deg (S.deg₂_re col.2 c) j
          · simp only [B₁', hj, ↓reduceIte, Complex.zero_re]; exact const_mem_lowDegree 1 0
      deg₁_im := fun row col => by
        rcases row with ⟨⟩ | ⟨j, c⟩
        · dsimp only [B₁']
          exact const_mem_lowDegree 1 _
        · by_cases hj : col.1 = j
          · simp only [B₁', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_im]
            exact Submodule.neg_mem _ (hblk_deg (S.deg₂_im col.2 c) j)
          · simp only [B₁', hj, ↓reduceIte, Complex.zero_im]; exact const_mem_lowDegree 1 0
      deg₂_re := fun row col => by
        rcases row with ⟨⟩ | ⟨j, c⟩
        · exact const_mem_lowDegree 1 0
        · by_cases hj : col.1 = j
          · simp only [B₂', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_re]
            exact hblk_deg (S.deg₁_re col.2 c) j
          · simp only [B₂', hj, ↓reduceIte, Complex.zero_re]; exact const_mem_lowDegree 1 0
      deg₂_im := fun row col => by
        rcases row with ⟨⟩ | ⟨j, c⟩
        · exact const_mem_lowDegree 1 0
        · by_cases hj : col.1 = j
          · simp only [B₂', hj, ↓reduceIte, Matrix.conjTranspose_apply, RCLike.star_def,
              Complex.conj_im]
            exact Submodule.neg_mem _ (hblk_deg (S.deg₁_im col.2 c) j)
          · simp only [B₂', hj, ↓reduceIte, Complex.zero_im]; exact const_mem_lowDegree 1 0
      M := Real.sqrt 2
      M_ge := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      opNorm₁ := fun x v => by
        rw [Real.sq_sqrt (by norm_num), Fintype.sum_sum_type, Fintype.sum_unique,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        have htop : (B₁' x *ᵥ v) (Sum.inl ()) = v (0, S.r₀) + v (1, S.r₀) := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : ∑ r : S.R, B₁' x (Sum.inl ()) (0, r) * v (0, r) = v (0, S.r₀) := by
            rw [sum_eq_single S.r₀]
            · simp [B₁']
            · intro r _ hr; simp [B₁', hr]
            · simp
          have h1 : ∑ r : S.R, B₁' x (Sum.inl ()) (1, r) * v (1, r) = v (1, S.r₀) := by
            rw [sum_eq_single S.r₀]
            · simp [B₁']
            · intro r _ hr; simp [B₁', hr]
            · simp
          rw [h0, h1]
        have hbot (j : Fin 2) (c : S.C) :
            (B₁' x *ᵥ v) (Sum.inr (j, c)) =
              ((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => if r = S.r₀ then 0 else v (j, r)) c := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
          rw [sum_eq_single j]
          · refine sum_congr rfl fun r _ => ?_
            by_cases hr : r = S.r₀
            · subst hr; simp [B₁', Matrix.conjTranspose_apply, S.B₂_r₀]
            · simp [B₁', hr]
          · intro j' _ hj'; simp [B₁', hj']
          · simp
        rw [htop]
        simp_rw [hbot]
        have h1 : ‖v (0, S.r₀) + v (1, S.r₀)‖ ^ 2 ≤
            2 * (‖v (0, S.r₀)‖ ^ 2 + ‖v (1, S.r₀)‖ ^ 2) := by
          have ht := norm_add_le (v (0, S.r₀)) (v (1, S.r₀))
          nlinarith [norm_nonneg (v (0, S.r₀) + v (1, S.r₀)),
            sq_nonneg (‖v (0, S.r₀)‖ - ‖v (1, S.r₀)‖)]
        have h2 (j : Fin 2) :
            ∑ c : S.C, ‖((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r =>
              if r = S.r₀ then 0 else v (j, r)) c‖ ^ 2 ≤
            2 * ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2 := by
          have hb := conjTranspose_opNorm_le (S.B₂ (splitBlock x j)) (Real.sqrt_nonneg 2)
            (fun u => by simpa [hM] using S.opNorm₂ (splitBlock x j) u)
            (fun r => if r = S.r₀ then 0 else v (j, r))
          rw [Real.sq_sqrt (by norm_num)] at hb
          refine hb.trans_eq ?_
          congr 1
          rw [← add_sum_erase univ _ (mem_univ S.r₀)]
          simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_add]
          exact sum_congr rfl fun r hr => by simp [(mem_erase.1 hr).1]
        have hsum2 : ∑ j : Fin 2, ∑ c : S.C,
            ‖((S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => if r = S.r₀ then 0 else v (j, r)) c‖ ^ 2 ≤
            2 * ∑ j : Fin 2, ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2 := by
          rw [mul_sum]; exact sum_le_sum fun j _ => h2 j
        have htot : ∑ j : Fin 2, (‖v (j, S.r₀)‖ ^ 2 + ∑ r ∈ univ.erase S.r₀, ‖v (j, r)‖ ^ 2) =
            ∑ j : Fin 2, ∑ r : S.R, ‖v (j, r)‖ ^ 2 :=
          sum_congr rfl fun j _ => add_sum_erase univ (fun r => ‖v (j, r)‖ ^ 2) (mem_univ S.r₀)
        rw [sum_add_distrib, Fin.sum_univ_two] at htot
        linarith
      opNorm₂ := fun x v => by
        rw [Real.sq_sqrt (by norm_num), Fintype.sum_sum_type, Fintype.sum_unique,
          Fintype.sum_prod_type, Fintype.sum_prod_type]
        have htop : (B₂' x *ᵥ v) (Sum.inl ()) = 0 := by simp [Matrix.mulVec, dotProduct, B₂']
        have hbot (j : Fin 2) (c : S.C) :
            (B₂' x *ᵥ v) (Sum.inr (j, c)) =
              ((S.B₁ (splitBlock x j))ᴴ *ᵥ fun r => v (j, r)) c := by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
          rw [sum_eq_single j]
          · simp [B₂']
          · intro j' _ hj'; simp [B₂', hj']
          · simp
        rw [htop]
        simp_rw [hbot]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        have hb := conjTranspose_opNorm_le (S.B₁ (splitBlock x j)) (Real.sqrt_nonneg 2)
          (fun u => by simpa [hM] using S.opNorm₁ (splitBlock x j) u) (fun r => v (j, r))
        rwa [Real.sq_sqrt (by norm_num)] at hb
      W₁ := S.W₀
      W₀ := 1 + 2 * S.W₁
      W₁_ge := S.W₀_ge
      W₀_ge := by linarith [S.W₁_ge]
      complete := fun x hx => by
        have hor : g (splitBlock x 0) = false ∨ g (splitBlock x 1) = false := by
          simp only [boolComp_apply, nand2] at hx
          cases h0 : g (splitBlock x 0) <;> cases h1 : g (splitBlock x 1) <;> simp_all
        obtain ⟨j₀, hj0⟩ : ∃ j₀ : Fin 2, g (splitBlock x j₀) = false := by
          rcases hor with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        obtain ⟨w, hw_ker, hw0, hw_norm⟩ := S.sound (splitBlock x j₀) hj0
        let v : Fin 2 × S.R → ℂ := fun p => if p.1 = j₀ then w p.2 else 0
        refine ⟨v, ?_, ?_⟩
        · funext row
          rcases row with ⟨⟩ | ⟨j, c⟩
          · rw [Pi.single_eq_same, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
            rw [sum_eq_single j₀]
            · rw [sum_eq_single S.r₀]
              · rw [Matrix.add_apply]; simp [B₁', B₂', v, hw0]
              · intro r _ hr; rw [Matrix.add_apply]; simp [B₁', B₂', hr]
              · simp
            · intro j _ hj; simp [v, hj]
            · simp
          · rw [Pi.single_eq_of_ne (Sum.inr_ne_inl)]
            have hbot : ((B₁' x + B₂' x) *ᵥ v) (Sum.inr (j, c)) =
                ((S.B₁ (splitBlock x j) + S.B₂ (splitBlock x j))ᴴ *ᵥ fun r => v (j, r)) c := by
              rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
              rw [sum_eq_single j]
              · refine sum_congr rfl fun r _ => ?_
                rw [Matrix.add_apply, Matrix.conjTranspose_add, Matrix.add_apply]
                simp only [B₁', B₂', ↓reduceIte]
                ring
              · intro j' _ hj'
                refine sum_eq_zero fun r _ => ?_
                rw [Matrix.add_apply]; simp [B₁', B₂', hj']
              · simp
            rw [hbot]
            by_cases hj : j = j₀
            · subst hj
              have : (fun r => v (j, r)) = w := by funext r; simp [v]
              rw [this, hw_ker, Pi.zero_apply]
            · have : (fun r => v (j, r)) = 0 := by funext r; simp [v, hj]
              rw [this, Matrix.mulVec_zero, Pi.zero_apply]
        · rw [Fintype.sum_prod_type, sum_eq_single j₀]
          · simpa [v] using hw_norm
          · intro j _ hj; simp [v, hj]
          · simp
      sound := fun x hx => by
        have hand : g (splitBlock x 0) = true ∧ g (splitBlock x 1) = true := by
          simp only [boolComp_apply, nand2] at hx
          cases h0 : g (splitBlock x 0) <;> cases h1 : g (splitBlock x 1) <;> simp_all
        obtain ⟨v₀, hv0_eq, hv0_norm⟩ := S.complete (splitBlock x 0) hand.1
        obtain ⟨v₁, hv1_eq, hv1_norm⟩ := S.complete (splitBlock x 1) hand.2
        let w : Unit ⊕ (Fin 2 × S.C) → ℂ := fun row =>
          match row with
          | Sum.inl () => 1
          | Sum.inr (j, c) => if j = 0 then -v₀ c else -v₁ c
        refine ⟨w, ?_, rfl, ?_⟩
        · funext ⟨j, r⟩
          have hcol : ((B₁' x + B₂' x)ᴴ *ᵥ w) (j, r) =
              (if r = S.r₀ then (1 : ℂ) else 0) +
              ((S.B₁ (splitBlock x j) + S.B₂ (splitBlock x j)) *ᵥ
                fun c => w (Sum.inr (j, c))) r := by
            rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
              Fintype.sum_prod_type]
            congr 1
            · by_cases hr : r = S.r₀ <;>
                (rw [Matrix.conjTranspose_apply, Matrix.add_apply]; simp [B₁', B₂', w, hr])
            · rw [Matrix.mulVec, dotProduct, sum_eq_single j]
              · refine sum_congr rfl fun c _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.add_apply]
                simp only [B₁', B₂', ↓reduceIte, Matrix.conjTranspose_apply, star_add, star_star]
                ring
              · intro j' _ hj'
                refine sum_eq_zero fun c _ => ?_
                rw [Matrix.conjTranspose_apply, Matrix.add_apply]
                simp [B₁', B₂', hj'.symm]
              · simp
          rw [hcol, Pi.zero_apply]
          fin_cases j
          · change (if r = S.r₀ then (1 : ℂ) else 0) +
              ((S.B₁ (splitBlock x 0) + S.B₂ (splitBlock x 0)) *ᵥ
                fun c => w (Sum.inr (0, c))) r = 0
            have : (fun c => w (Sum.inr (0, c))) = (-1 : ℂ) • v₀ := by funext c; simp [w]
            rw [this, Matrix.mulVec_smul, hv0_eq]
            by_cases hr : r = S.r₀ <;> simp [hr]
          · change (if r = S.r₀ then (1 : ℂ) else 0) +
              ((S.B₁ (splitBlock x 1) + S.B₂ (splitBlock x 1)) *ᵥ
                fun c => w (Sum.inr (1, c))) r = 0
            have : (fun c => w (Sum.inr (1, c))) = (-1 : ℂ) • v₁ := by funext c; simp [w]
            rw [this, Matrix.mulVec_smul, hv1_eq]
            by_cases hr : r = S.r₀ <;> simp [hr]
        · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, Fin.sum_univ_two]
          simp only [w, norm_one, one_pow, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
            norm_neg]
          linarith }

/-- `DecompSpanProgram` for `recBool nand2 k` with `M = √2` and witness sizes
`W₁ ≤ 2^(k/2 + 1) - 1`, `W₀ ≤ 2^((k+1)/2 + 1) - 1`. -/
private theorem exists_spanProgram_recNand (k : ℕ) :
    ∃ S : DecompSpanProgram (2 ^ k) (recBool nand2 k),
      S.M = Real.sqrt 2 ∧
      S.W₁ ≤ (2 : ℝ) ^ (k / 2 + 1) - 1 ∧
      S.W₀ ≤ (2 : ℝ) ^ ((k + 1) / 2 + 1) - 1 := by
  induction k with
  | zero =>
    refine ⟨spanProgramId (by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)), rfl, ?_, ?_⟩ <;>
      (simp [spanProgramId]; norm_num)
  | succ k ih =>
    obtain ⟨S, hM, hW1, hW0⟩ := ih
    let S' := spanProgramNand2Step S hM
    let e : Fin (2 * 2 ^ k) ≃ Fin (2 ^ (k + 1)) := finCongr (pow_succ' 2 k).symm
    let S'' : DecompSpanProgram (2 ^ (k + 1)) (recBool nand2 (k + 1)) :=
      { R := S'.R
        C := S'.C
        r₀ := S'.r₀
        B₁ := fun x => S'.B₁ (x ∘ e)
        B₂ := fun x => S'.B₂ (x ∘ e)
        B₂_r₀ := fun x j => S'.B₂_r₀ (x ∘ e) j
        deg₁_re := fun i j => lowDegree_comp_equiv e (S'.deg₁_re i j)
        deg₁_im := fun i j => lowDegree_comp_equiv e (S'.deg₁_im i j)
        deg₂_re := fun i j => lowDegree_comp_equiv e (S'.deg₂_re i j)
        deg₂_im := fun i j => lowDegree_comp_equiv e (S'.deg₂_im i j)
        M := Real.sqrt 2
        M_ge := S'.M_ge
        opNorm₁ := fun x v => S'.opNorm₁ (x ∘ e) v
        opNorm₂ := fun x v => S'.opNorm₂ (x ∘ e) v
        W₁ := S'.W₁
        W₀ := S'.W₀
        W₁_ge := S'.W₁_ge
        W₀_ge := S'.W₀_ge
        complete := fun x hx => S'.complete (x ∘ e)
          (by rw [← recBool_succ_eq_boolComp_outer nand2 k x]; exact hx)
        sound := fun x hx => S'.sound (x ∘ e)
          (by rw [← recBool_succ_eq_boolComp_outer nand2 k x]; exact hx) }
    refine ⟨S'', rfl, ?_, ?_⟩
    · exact hW0
    · change 1 + 2 * S.W₁ ≤ (2 : ℝ) ^ ((k + 1 + 1) / 2 + 1) - 1
      have hexp : (k + 1 + 1) / 2 + 1 = (k / 2 + 1) + 1 := by omega
      rw [hexp, pow_succ]
      linarith

/-- Corollary 3.4 upper bound (`lem: approximate degree of recMaj`):
`adeg_{1/3}(Maj_3^d) ≤ 288 * 2^d` for every depth `d`. -/
theorem corollary_3_4_recMaj_adeg_ub (d : ℕ) :
    approxDegree (1 / 3) (recBool maj3 d) ≤ 288 * 2 ^ d := by
  obtain ⟨S, hM, hW1, hW0⟩ := exists_spanProgram_recMaj d
  have h1 := approxDegree_le_of_decompSpanProgram S
  have heq : approxDegree (1 / 3) (recBool maj3 d) =
      approxDegree (1 / 3) (fun x => if Even d then recBool maj3 d x else !recBool maj3 d x) := by
    by_cases he : Even d
    · simp [he]
    · simp only [he, ↓reduceIte, approxDegree_not]
  rw [heq]
  refine h1.trans ?_
  have hmax : max S.W₁ S.W₀ ≤ 3 * (2 : ℝ) ^ d :=
    max_le (by linarith) (by linarith)
  have hceil : Nat.ceil (24 * S.M * max S.W₁ S.W₀) ≤ 72 * 2 ^ d := by
    rw [Nat.ceil_le, hM]
    push_cast
    nlinarith
  omega

/-- Corollary 3.6 upper bound (`lem: approximate degree of and-or formula`):
`adeg_{1/3}((AND_2 ∘ OR_2)^d) ≤ 288 * 2^d` for every depth `d`. -/
theorem corollary_3_6_andOr_adeg_ub (d : ℕ) :
    approxDegree (1 / 3) (recBool andOr2 d) ≤ 288 * 2 ^ d := by
  have hrel : ∃ e : Fin (4 ^ d) ≃ Fin (2 ^ (2 * d)),
      ∀ x : BitString (4 ^ d),
        recBool andOr2 d x = !recBool nand2 (2 * d) (fun i => !(x (e.symm i))) := by
    induction d with
    | zero =>
      refine ⟨Equiv.refl (Fin 1), fun x => by simp [recBool_zero]⟩
    | succ d ih =>
      obtain ⟨e, he⟩ := ih
      let e1 : Fin (4 ^ (d + 1)) ≃ Fin 4 × Fin (4 ^ d) :=
        (finCongr (pow_succ' 4 d)).trans finProdFinEquiv.symm
      let e2 : Fin 4 ≃ Fin 2 × Fin 2 := (@finProdFinEquiv 2 2).symm
      let e3 : Fin (2 ^ (2 * (d + 1))) ≃ Fin 2 × Fin 2 × Fin (2 ^ (2 * d)) :=
        ((finCongr (show 2 ^ (2 * (d + 1)) = 2 * (2 * 2 ^ (2 * d)) by
          rw [show 2 * (d + 1) = 2 * d + 2 by ring, pow_add]; ring)).trans
          finProdFinEquiv.symm).trans ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv.symm)
      let e' : Fin (4 ^ (d + 1)) ≃ Fin (2 ^ (2 * (d + 1))) :=
        (e1.trans ((e2.prodCongr e).trans (Equiv.prodAssoc _ _ _))).trans e3.symm
      refine ⟨e', fun x => ?_⟩
      have hL : recBool andOr2 (d + 1) x =
          and2 (fun a : Fin 2 => or2 (fun b : Fin 2 =>
            recBool andOr2 d (splitBlock (x ∘ (finCongr (pow_succ' 4 d)).symm)
              (finProdFinEquiv (a, b))))) := by
        rw [recBool_succ_eq_boolComp_outer andOr2 d x]
        rfl
      have hR : recBool nand2 (2 * (d + 1)) (fun i => !(x (e'.symm i))) =
          nand2 (fun a : Fin 2 => nand2 (fun b : Fin 2 =>
            recBool nand2 (2 * d) (fun l =>
              !(x (e'.symm (e3.symm (a, b, l))))))) := by
        have hstep2 : ∀ y : BitString (2 ^ (2 * (d + 1))),
            recBool nand2 (2 * (d + 1)) y =
              nand2 (fun a : Fin 2 => nand2 (fun b : Fin 2 =>
                recBool nand2 (2 * d) (fun l => y (e3.symm (a, b, l))))) := by
          intro y
          change recBool nand2 ((2 * d + 1) + 1) y = _
          rw [recBool_succ_eq_boolComp_outer nand2 (2 * d + 1) y]
          simp only [boolComp_apply]
          congr 1; funext a
          rw [recBool_succ_eq_boolComp_outer nand2 (2 * d)]
          simp only [boolComp_apply]
          congr 1; funext b; congr 1; funext l
          change y (finCongr (pow_succ' 2 (2 * d + 1)).symm (finProdFinEquiv (a,
            finCongr (pow_succ' 2 (2 * d)).symm (finProdFinEquiv (b, l))))) = _
          congr 1; apply Fin.ext
          simp only [e3, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply,
            Equiv.refl_apply, finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv,
            Equiv.coe_fn_mk, pow_succ]
          ring
        exact hstep2 (fun i => !(x (e'.symm i)))
      rw [hL, hR]
      have hmatch (a b : Fin 2) :
          recBool andOr2 d (splitBlock (x ∘ (finCongr (pow_succ' 4 d)).symm)
            (finProdFinEquiv (a, b))) =
          !recBool nand2 (2 * d) (fun l => !(x (e'.symm (e3.symm (a, b, l))))) := by
        rw [he]
        congr 2; funext l; congr 2
        simp [e', e1, e2, splitBlock_apply]
      simp_rw [hmatch]
      rw [and2_apply, or2_apply, or2_apply]
      simp only [nand2]
      generalize recBool nand2 (2 * d) (fun l => !(x (e'.symm (e3.symm (0, 0, l))))) = b00
      generalize recBool nand2 (2 * d) (fun l => !(x (e'.symm (e3.symm (0, 1, l))))) = b01
      generalize recBool nand2 (2 * d) (fun l => !(x (e'.symm (e3.symm (1, 0, l))))) = b10
      generalize recBool nand2 (2 * d) (fun l => !(x (e'.symm (e3.symm (1, 1, l))))) = b11
      cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;> rfl
  obtain ⟨e, he⟩ := hrel
  have heq :
      approxDegree (1 / 3) (recBool andOr2 d) = approxDegree (1 / 3) (recBool nand2 (2 * d)) := by
    have hfun : recBool andOr2 d = fun x =>
        !(fun y : BitString (2 ^ (2 * d)) => recBool nand2 (2 * d) (fun i => !y i))
          (fun i => x (e.symm i)) := by
      funext x; exact he x
    rw [hfun, approxDegree_not,
      approxDegree_comp_equiv (fun y : BitString (2 ^ (2 * d)) =>
        recBool nand2 (2 * d) (fun i => !y i)) e.symm (1 / 3),
      approxDegree_comp_not (recBool nand2 (2 * d)) (1 / 3)]
  rw [heq]
  obtain ⟨S, hM, hW1, hW0⟩ := exists_spanProgram_recNand (2 * d)
  have h1 := approxDegree_le_of_decompSpanProgram S
  refine h1.trans ?_
  have h2d1 : (2 * d) / 2 + 1 = d + 1 := by omega
  have h2d2 : (2 * d + 1) / 2 + 1 = d + 1 := by omega
  rw [h2d1] at hW1; rw [h2d2] at hW0
  have hmax : max S.W₁ S.W₀ ≤ (2 : ℝ) ^ (d + 1) := by
    have h1' : S.W₁ ≤ (2 : ℝ) ^ (d + 1) := by linarith
    have h2' : S.W₀ ≤ (2 : ℝ) ^ (d + 1) := by linarith
    exact max_le h1' h2'
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hceil : Nat.ceil (24 * S.M * max S.W₁ S.W₀) ≤ 72 * 2 ^ d := by
    rw [Nat.ceil_le, hM]
    push_cast
    have h2pow : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
    rw [h2pow] at hmax
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith [Real.sqrt_nonneg 2]
  omega

end Papers.arxiv_2407_08385
