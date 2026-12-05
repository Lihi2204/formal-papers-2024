module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.Defs
public import Papers.arxiv_2407_09666.Consequences
public import Papers.arxiv_2407_09666.BlockSubgroups
public import Papers.arxiv_2407_09666.EventualCommutativity

/-!
# General Two-Term Identities and the Case `q ≠ 1`

Formalization of Section 4 (`main.tex:531-601`) of Berele, Danchev, and Tenner,
"Two-Term Polynomial Identities" (`arXiv:2407.09666`), under standard Lean axioms:

1. **Middle block embedding `embedMiddle` and `middleCommDeg`**: embedding `S_m` into
   `S_{i + m + r}` fixing the first `i` and last `r` letters.
2. **Sandwich lifting lemma (`sandwich_mem_nonUnitalTIdealSpan`)**: if an algebra `A` annihilates
   `u · g₀(v) · w` for all prefix/suffix lists of lengths `i` and `r`, it annihilates
   `u · g(v) · w` for every `g ∈ nonUnitalTIdealSpan F {g₀}`.
3. **Theorem `thm:general sigma` (`main.tex:541-563`, repaired)**: algebras satisfying `f_σ`
   where `σ` fixes the first `i` and last `r` letters and fixes neither `i` nor `i + m - 1`
   satisfy `f_τ` for all `τ ∈ S_k` (`k ≥ i + middleCommDeg m σ_mid + r`) fixing the first `i`
   and last `r` letters.
4. **Section 4.2 (`q ≠ 1`, `main.tex:565-601`)**:
   - Power nilpotency `x^n = 0` (`main.tex:571`).
   - `q`-weighted Latyshev equations and eventual commutativity of degree `2n + 1`
     (`main.tex:573-580`).
   - `q`-weighted general Lemma (`main.tex:584-586`, repaired bound `i + (2(j - i) + 1) + (n - j)`).
   - Theorem `thm:nil` (`main.tex:590-601`): over a field `F`, any algebra satisfying `x_1⋯x_n =
     q x_σ` (`q ≠ 1`) is nilpotent (`idealPow ⊤ k = ⊥` and every `k`-fold product vanishes).
-/

public section

namespace Papers.arxiv_2407_09666

open Equiv (Perm swap)
open Equiv.Perm (viaEmbedding viaEmbedding_apply viaEmbedding_apply_of_notMem)
open NonUnitalFreeAlgebra (eval permWord permWord_def)
open FreeSemigroup (lift ofFin lift_ofFin_succ)
open MulOpposite (op unop)

/-! ### 1. Middle Block Embedding and `middleCommDeg` -/

section MiddleBlock

/-- Embedding `Fin m ↪ Fin (i + m + r)` shifting indices by `i`. -/
def middleEmb (i m r : ℕ) : Fin m ↪ Fin (i + m + r) where
  toFun x := ⟨i + x.1, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

@[simp]
theorem middleEmb_apply {i m r : ℕ} (x : Fin m) :
    (middleEmb i m r x).1 = i + x.1 := by rfl

/-- Embed a permutation `σ : Perm (Fin m)` into `Perm (Fin (i + m + r))` acting on `{i, ...,
i + m - 1}` and fixing `< i` and `≥ i + m`. -/
noncomputable def embedMiddle (i r : ℕ) {m : ℕ} (σ : Perm (Fin m)) : Perm (Fin (i + m + r)) :=
  viaEmbedding σ (middleEmb i m r)

theorem embedMiddle_def (i r : ℕ) {m : ℕ} (σ : Perm (Fin m)) :
    embedMiddle i r σ = viaEmbedding σ (middleEmb i m r) := by rfl

theorem embedMiddle_apply_middle {i m r : ℕ} (σ : Perm (Fin m)) (x : Fin m) :
    embedMiddle i r σ (middleEmb i m r x) = middleEmb i m r (σ x) :=
  viaEmbedding_apply σ (middleEmb i m r) x

theorem embedMiddle_apply_lt {i m r : ℕ} (σ : Perm (Fin m)) {x : Fin (i + m + r)} (hx : x.1 < i) :
    embedMiddle i r σ x = x := by
  refine viaEmbedding_apply_of_notMem σ (middleEmb i m r) x ?_
  rintro ⟨y, rfl⟩; simp at hx

theorem embedMiddle_apply_ge {i m r : ℕ} (σ : Perm (Fin m)) {x : Fin (i + m + r)}
    (hx : i + m ≤ x.1) : embedMiddle i r σ x = x := by
  refine viaEmbedding_apply_of_notMem σ (middleEmb i m r) x ?_
  rintro ⟨y, rfl⟩; have := y.isLt; simp at hx; omega

@[simp]
theorem embedMiddle_one (i m r : ℕ) :
    embedMiddle i r (1 : Perm (Fin m)) = 1 := by
  ext x
  by_cases hx : ∃ y, middleEmb i m r y = x
  · rcases hx with ⟨y, rfl⟩; simp [embedMiddle_apply_middle]
  · simp [embedMiddle_def, viaEmbedding_apply_of_notMem _ _ _ hx]

/-- Any permutation `σ : Perm (Fin (i + m + r))` fixing `< i` and `≥ i + m` is `embedMiddle i r`
of a unique `σ_mid : Perm (Fin m)`. -/
theorem exists_embedMiddle_of_fixes {i m r : ℕ} {σ : Perm (Fin (i + m + r))}
    (hL : ∀ x : Fin (i + m + r), x.1 < i → σ x = x)
    (hR : ∀ x : Fin (i + m + r), i + m ≤ x.1 → σ x = x) :
    ∃ σ_mid : Perm (Fin m), embedMiddle i r σ_mid = σ := by
  have hmem : ∀ x : Fin m, i ≤ (σ (middleEmb i m r x)).1 ∧ (σ (middleEmb i m r x)).1 < i + m := by
    intro x
    refine ⟨?_, ?_⟩
    · by_contra h
      have hfix := hL (σ (middleEmb i m r x)) (lt_of_not_ge h)
      have hv := congrArg Fin.val (σ.injective hfix); simp at hv; omega
    · by_contra h
      have hfix := hR (σ (middleEmb i m r x)) (le_of_not_gt h)
      have hv := congrArg Fin.val (σ.injective hfix); have := x.isLt; simp at hv; omega
  have hmem_inv : ∀ x : Fin m,
      i ≤ (σ.symm (middleEmb i m r x)).1 ∧ (σ.symm (middleEmb i m r x)).1 < i + m := by
    intro x
    have happ : σ (σ.symm (middleEmb i m r x)) = middleEmb i m r x := σ.apply_symm_apply _
    refine ⟨?_, ?_⟩
    · by_contra h
      have hfix := hL (σ.symm (middleEmb i m r x)) (lt_of_not_ge h)
      rw [happ] at hfix
      have hv := congrArg Fin.val hfix; simp at hv; omega
    · by_contra h
      have hfix := hR (σ.symm (middleEmb i m r x)) (le_of_not_gt h)
      rw [happ] at hfix
      have hv := congrArg Fin.val hfix; have := x.isLt; simp at hv; omega
  let σ_mid : Perm (Fin m) :=
    { toFun := fun x ↦ ⟨(σ (middleEmb i m r x)).1 - i, by have := hmem x; omega⟩
      invFun := fun x ↦ ⟨(σ.symm (middleEmb i m r x)).1 - i, by have := hmem_inv x; omega⟩
      left_inv := fun x ↦ by
        apply Fin.ext
        have h1 : middleEmb i m r ⟨(σ (middleEmb i m r x)).1 - i, by have := hmem x; omega⟩ =
            σ (middleEmb i m r x) := Fin.ext (by have := (hmem x).1; simp; omega)
        change (σ.symm (middleEmb i m r _)).1 - i = x.1
        rw [h1, Equiv.symm_apply_apply]; simp
      right_inv := fun x ↦ by
        apply Fin.ext
        have h1 : middleEmb i m r ⟨(σ.symm (middleEmb i m r x)).1 - i,
            by have := hmem_inv x; omega⟩ = σ.symm (middleEmb i m r x) :=
          Fin.ext (by have := (hmem_inv x).1; simp; omega)
        change (σ (middleEmb i m r _)).1 - i = x.1
        rw [h1, Equiv.apply_symm_apply]; simp }
  refine ⟨σ_mid, ?_⟩
  ext x
  by_cases hlt : x.1 < i
  · rw [embedMiddle_apply_lt _ hlt, hL x hlt]
  · by_cases hge : i + m ≤ x.1
    · rw [embedMiddle_apply_ge _ hge, hR x hge]
    · have hxeq : x = middleEmb i m r ⟨x.1 - i, by omega⟩ := Fin.ext (by simp; omega)
      rw [hxeq, embedMiddle_apply_middle]
      have hlo := (hmem ⟨x.1 - i, by omega⟩).1
      change i + ((σ (middleEmb i m r ⟨x.1 - i, by omega⟩)).1 - i) = _
      omega

/-- Exact eventual commutativity degree from Theorem `thm:main` (with sharp repair at `n = 4,
σ = (13)(24)`) for a permutation `σ : Perm (Fin m)` fixing neither endpoint. -/
def middleCommDeg (m : ℕ) (σ : Perm (Fin m)) : ℕ :=
  if m ≤ 2 then 2
  else if m = 3 then 4
  else if h : m = 4 then (if (h ▸ σ) = swap (0 : Fin 4) 2 * swap 1 3 then 6 else 5)
  else 2 * m - 3

theorem middleCommDeg_ge_two (m : ℕ) (σ : Perm (Fin m)) : 2 ≤ middleCommDeg m σ := by
  unfold middleCommDeg
  split_ifs <;> omega

theorem isEventuallyCommutativeDeg_middleCommDeg {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {m : ℕ} (hm2 : 2 ≤ m) {σ : Perm (Fin m)}
    (hσ : SatisfiesPermId F A (by omega : 0 < m) σ)
    (hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hσlast : σ ⟨m - 1, by omega⟩ ≠ ⟨m - 1, by omega⟩) :
    IsEventuallyCommutativeDeg F A (middleCommDeg m σ) := by
  unfold middleCommDeg
  by_cases hm2e : m ≤ 2
  · have hm : m = 2 := by omega
    subst hm
    simp only [le_refl, ↓reduceIte]
    have hσeq : σ = swap (0 : Fin 2) 1 := by
      have h1 : σ 0 = 1 := by
        generalize hv : σ 0 = v; fin_cases v
        · exact (hσ0 hv).elim
        · rfl
      have h2 : σ 1 = 0 := by
        generalize hv : σ 1 = v; fin_cases v
        · rfl
        · exact absurd (σ.injective (hv.trans h1.symm)) (by decide)
      apply Equiv.ext; intro x; fin_cases x <;> [exact h1; exact h2]
    rw [isEventuallyCommutativeDeg_iff_permSubgroup_eq_top le_rfl, eq_top_iff]
    intro τ _
    have h12 : τ = 1 ∨ τ = swap (0 : Fin 2) 1 := by
      generalize h0 : τ 0 = v0; generalize h1 : τ 1 = v1
      fin_cases v0 <;> fin_cases v1
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
      · left; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
      · right; apply Equiv.ext; intro x; fin_cases x <;> [exact h0; exact h1]
      · exact absurd (τ.injective (h0.trans h1.symm)) (by decide)
    rcases h12 with rfl | rfl
    · exact Subgroup.one_mem _
    · exact (mem_permSubgroup_iff _).mpr (hσeq ▸ hσ)
  · simp only [hm2e, ↓reduceIte]
    by_cases hm3 : m = 3
    · subst hm3; simp only [↓reduceIte]
      exact isEventuallyCommutativeDeg_of_not_fix_endpoints_three hσ hσ0 hσlast
    · simp only [hm3, ↓reduceIte]
      by_cases hm4 : m = 4
      · subst hm4; simp only [↓reduceDIte]
        by_cases hne : σ = swap (0 : Fin 4) 2 * swap 1 3
        · simp only [hne, ↓reduceIte]
          exact isEventuallyCommutativeDeg_of_not_fix_endpoints_four hσ hσ0 hσlast
        · simp only [hne, ↓reduceIte]
          exact isEventuallyCommutativeDeg_of_not_fix_endpoints_four_of_ne hσ hσ0 hσlast hne
      · simp only [hm4, ↓reduceDIte]
        exact isEventuallyCommutativeDeg_of_not_fix_endpoints_ge_five (by omega) hσ hσ0 hσlast

end MiddleBlock

/-! ### 2. Sandwich Lifting and Theorem `thm:general sigma` -/

section SandwichAndGeneral

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Left-multiplication of `x` by a list of factors `u = [u_0, ..., u_{i-1}]`. -/
def leftMul (u : List A) (x : A) : A := u.foldr (· * ·) x

/-- Right-multiplication of `x` by a list of factors `w = [w_0, ..., w_{r-1}]`. -/
def rightMul (x : A) (w : List A) : A := w.foldl (· * ·) x

@[simp] theorem leftMul_nil (x : A) : leftMul [] x = x := by rfl
@[simp] theorem leftMul_cons (a : A) (u : List A) (x : A) :
    leftMul (a :: u) x = a * leftMul u x := by rfl
@[simp] theorem rightMul_nil (x : A) : rightMul x [] = x := by rfl
@[simp] theorem rightMul_cons (x a : A) (w : List A) :
    rightMul x (a :: w) = rightMul (x * a) w := by rfl

private lemma leftMul_zero (u : List A) : leftMul u (0 : A) = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private lemma leftMul_add (u : List A) (x y : A) :
    leftMul u (x + y) = leftMul u x + leftMul u y := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih, mul_add]

private lemma leftMul_neg (u : List A) (x : A) : leftMul u (-x) = -leftMul u x := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih]

private lemma leftMul_sub (u : List A) (x y : A) :
    leftMul u (x - y) = leftMul u x - leftMul u y := by
  rw [sub_eq_add_neg, leftMul_add, leftMul_neg, ← sub_eq_add_neg]

omit [IsScalarTower F A A] in
private lemma leftMul_smul (u : List A) (c : F) (x : A) :
    leftMul u (c • x) = c • leftMul u x := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih, mul_smul_comm]

private lemma rightMul_zero (w : List A) : rightMul (0 : A) w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

private lemma rightMul_add (x y : A) (w : List A) :
    rightMul (x + y) w = rightMul x w + rightMul y w := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih => simp [add_mul, ih]

private lemma rightMul_neg (x : A) (w : List A) : rightMul (-x) w = -rightMul x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [ih]

private lemma rightMul_sub (x y : A) (w : List A) :
    rightMul (x - y) w = rightMul x w - rightMul y w := by
  rw [sub_eq_add_neg, rightMul_add, rightMul_neg, ← sub_eq_add_neg]

omit [SMulCommClass F A A] in
private lemma rightMul_smul (c : F) (x : A) (w : List A) :
    rightMul (c • x) w = c • rightMul x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [smul_mul_assoc, ih]

private lemma leftMul_mul_assoc (u : List A) (x y : A) :
    leftMul u (x * y) = leftMul u x * y := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [ih, mul_assoc]

private lemma rightMul_leftMul_assoc (u : List A) (x : A) (w : List A) :
    rightMul (leftMul u x) w = leftMul u (rightMul x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp [← leftMul_mul_assoc, ih]

private lemma leftMul_append_singleton (u : List A) (a x : A) :
    leftMul (u ++ [a]) x = leftMul u (a * x) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]

private lemma leftMul_rightMul_mul_left {i r : ℕ} (a x : A) (u w : List A)
    (hu : u.length = i) (hw : w.length = r)
    (h : ∀ u' w' : List A, u'.length = i → w'.length = r → rightMul (leftMul u' x) w' = 0) :
    rightMul (leftMul u (a * x)) w = 0 := by
  rcases u.eq_nil_or_concat with rfl | ⟨u₀, b, rfl⟩
  · rw [leftMul_nil, show rightMul (a * x) w = a * rightMul x w from by
      simpa using rightMul_leftMul_assoc [a] x w]
    rw [show rightMul x w = rightMul (leftMul [] x) w from rfl, h [] w hu hw, mul_zero]
  · rw [List.concat_eq_append, leftMul_append_singleton, ← mul_assoc, ← leftMul_append_singleton]
    exact h (u₀ ++ [b * a]) w (by simp at hu ⊢; omega) hw

private lemma leftMul_rightMul_mul_right {i r : ℕ} (x b : A) (u w : List A)
    (hu : u.length = i) (hw : w.length = r)
    (h : ∀ u' w' : List A, u'.length = i → w'.length = r → rightMul (leftMul u' x) w' = 0) :
    rightMul (leftMul u (x * b)) w = 0 := by
  rcases w with _ | ⟨c, w₀⟩
  · rw [rightMul_nil, leftMul_mul_assoc]
    rw [show leftMul u x = rightMul (leftMul u x) [] from rfl, h u [] hu hw, zero_mul]
  · rw [rightMul_cons, leftMul_mul_assoc, mul_assoc, ← rightMul_cons]
    exact h u ((b * c) :: w₀) hu hw

/-- Sandwich lifting lemma (`main.tex:554-562`): if `A` annihilates `u · g₀(v) · w` for all
prefix/suffix lists of lengths `i` and `r` and all substitutions `v : ℕ → A`, then `A`
annihilates `u · g(v) · w` for every `g ∈ nonUnitalTIdealSpan F {g₀}`. -/
theorem sandwich_mem_nonUnitalTIdealSpan {i r : ℕ} {g₀ : NonUnitalFreeAlgebra F ℕ}
    (h₀ : ∀ (u w : List A), u.length = i → w.length = r → ∀ v : ℕ → A,
      rightMul (leftMul u (eval (R := F) v g₀)) w = 0)
    {g : NonUnitalFreeAlgebra F ℕ} (hg : g ∈ nonUnitalTIdealSpan F {g₀})
    (u w : List A) (hu : u.length = i) (hw : w.length = r) (v : ℕ → A) :
    rightMul (leftMul u (eval (R := F) v g)) w = 0 := by
  have hrec : ∀ f ∈ nonUnitalTIdealSpan F {g₀},
      ∀ (u w : List A), u.length = i → w.length = r → ∀ v : ℕ → A,
        rightMul (leftMul u (eval (R := F) v f)) w = 0 := by
    intro f hf
    refine nonUnitalTIdealSpan_induction
      (p := fun f _ ↦ ∀ (u w : List A), u.length = i → w.length = r → ∀ v : ℕ → A,
        rightMul (leftMul u (eval (R := F) v f)) w = 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf
    · intro f' hf' u w hu hw v
      rw [Set.mem_singleton_iff] at hf'; subst hf'
      exact h₀ u w hu hw v
    · intro u w _ _ v; simp [leftMul_zero, rightMul_zero]
    · intro f₁ f₂ _ _ ih₁ ih₂ u w hu hw v
      simp [map_add, leftMul_add, rightMul_add, ih₁ u w hu hw v, ih₂ u w hu hw v]
    · intro f₁ _ ih u w hu hw v
      simp [map_neg, leftMul_neg, rightMul_neg, ih u w hu hw v]
    · intro a f₁ _ ih u w hu hw v
      rw [map_mul]
      exact leftMul_rightMul_mul_left (eval (R := F) v a) (eval (R := F) v f₁) u w hu hw
        (fun u' w' hu' hw' ↦ ih u' w' hu' hw' v)
    · intro f₁ b _ ih u w hu hw v
      rw [map_mul]
      exact leftMul_rightMul_mul_right (eval (R := F) v f₁) (eval (R := F) v b) u w hu hw
        (fun u' w' hu' hw' ↦ ih u' w' hu' hw' v)
    · intro c f₁ _ ih u w hu hw v
      simp [map_smul, leftMul_smul, rightMul_smul, ih u w hu hw v]
    · intro φ f₁ _ ih u w hu hw v
      have hcomp : eval (R := F) v (φ f₁) =
          eval (R := F) (fun n ↦ eval (R := F) v (φ (NonUnitalFreeAlgebra.of (R := F) n))) f₁ :=
        DFunLike.congr_fun
          (NonUnitalFreeAlgebra.hom_ext
            (φ₁ := (eval (R := F) v).comp φ)
            (φ₂ := eval (R := F)
              (fun n ↦ eval (R := F) v (φ (NonUnitalFreeAlgebra.of (R := F) n))))
            (fun n ↦ by simp)) f₁
      rw [hcomp]
      exact ih u w hu hw (fun n ↦ eval (R := F) v (φ (NonUnitalFreeAlgebra.of (R := F) n)))
  exact hrec g hg u w hu hw v

private lemma lift_permWord_finCongr {k l : ℕ} (hk : 0 < k) (h : k = l) (v : Fin l → A)
    (μ : Perm (Fin k)) :
    lift (v ∘ finCongr h) (permWord hk μ) =
      lift v (permWord (h ▸ hk) ((finCongr h).permCongr μ)) := by
  subst h
  have h1 : (finCongr rfl).permCongr μ = μ := by ext x; simp
  rw [h1]; rfl

private lemma lift_permWord_finCongr_symm {k l : ℕ} (hl : 0 < l) (h : k = l) (v : Fin k → A)
    (μ : Perm (Fin l)) :
    lift (v ∘ (finCongr h).symm) (permWord hl μ) =
      lift v (permWord (h.symm ▸ hl) ((finCongr h).symm.permCongr μ)) := by
  subst h
  have h1 : (finCongr rfl).symm.permCongr μ = μ := by ext x; simp
  rw [h1]; rfl

private lemma lift_permWord_one_head {k : ℕ} (hk : 0 < k) (f : Fin (k + 1) → A) :
    lift f (permWord (Nat.succ_pos k) 1) = f 0 * lift (f ∘ Fin.succ) (permWord hk 1) := by
  rw [permWord_def, lift_ofFin_succ _ hk]
  simp only [Equiv.Perm.one_apply]
  congr 1; rw [permWord_def]
  have hm1 : ofFin hk (⇑(1 : Perm (Fin (k + 1))) ∘ Fin.succ) =
      FreeSemigroup.map Fin.succ (ofFin hk (⇑(1 : Perm (Fin k)))) := by
    rw [FreeSemigroup.map_ofFin]; rfl
  rw [hm1]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
      (lift f).comp (FreeSemigroup.map Fin.succ) = lift (f ∘ Fin.succ)) _

private lemma lift_permWord_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (f : Fin (a + b) → A) :
    lift f (permWord (by omega : 0 < a + b) 1) =
      lift (fun t : Fin a ↦ f ⟨t.1, by omega⟩) (permWord ha 1) *
      lift (fun t : Fin b ↦ f ⟨a + t.1, by omega⟩) (permWord hb 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    have hcab : (a + b) + 1 = (a + 1) + b := by omega
    have hhead : lift f (permWord (by omega : 0 < (a + 1) + b) 1) =
        f ⟨0, by omega⟩ *
          lift (fun t : Fin (a + b) ↦ f ⟨t.1 + 1, by omega⟩) (permWord (by omega) 1) := by
      have h1 := lift_permWord_finCongr (by omega : 0 < (a + b) + 1) hcab f 1
      have hone : (finCongr hcab).permCongr (1 : Perm (Fin ((a + b) + 1))) = 1 := by ext x; simp
      rw [hone] at h1
      rw [← h1, lift_permWord_one_head (by omega : 0 < a + b)]
      congr 1
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [hhead]
      have h0b : b = 0 + b := (Nat.zero_add b).symm
      have hc := lift_permWord_finCongr hb h0b (fun t : Fin (0 + b) ↦ f ⟨t.1 + 1, by omega⟩) 1
      have hone : (finCongr h0b).permCongr (1 : Perm (Fin b)) = 1 := by ext x; simp
      rw [hone] at hc
      rw [← hc]
      congr 1
      refine congrArg (fun g ↦ lift g _) (funext fun t ↦ ?_)
      simp only [Function.comp_apply]; congr 1; apply Fin.ext; simp; omega
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha0
      have hstep := ih ha' (fun t : Fin (a + b) ↦ f ⟨t.1 + 1, by omega⟩)
      have hL2 : lift (fun t : Fin (a + 1) ↦ f ⟨t.1, by omega⟩) (permWord (Nat.succ_pos a) 1) =
          f ⟨0, by omega⟩ * lift (fun t : Fin a ↦ f ⟨t.1 + 1, by omega⟩) (permWord ha' 1) := by
        rw [lift_permWord_one_head ha']
        congr 1
      rw [hhead, hstep, hL2, mul_assoc]
      congr 1; congr 1
      refine congrArg (fun g ↦ lift g _) (funext fun t ↦ ?_)
      congr 1; apply Fin.ext; simp; omega

private lemma leftMul_ofFn_eq_lift {a : ℕ} (ha : 0 < a) (u : Fin a → A) (x : A) :
    leftMul (List.ofFn u) x = lift u (permWord ha 1) * x := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [permWord_def, FreeSemigroup.ofFin_one]
    · have ha' : 0 < a := Nat.pos_of_ne_zero ha0
      rw [List.ofFn_succ, leftMul_cons, ih ha' (fun i ↦ u i.succ), ← mul_assoc,
        lift_permWord_one_head ha']
      rfl

private lemma rightMul_ofFn_eq_lift {b : ℕ} (hb : 0 < b) (x : A) (w : Fin b → A) :
    rightMul x (List.ofFn w) = x * lift w (permWord hb 1) := by
  induction b generalizing x with
  | zero => omega
  | succ b ih =>
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [permWord_def, FreeSemigroup.ofFin_one]
    · have hb' : 0 < b := Nat.pos_of_ne_zero hb0
      rw [List.ofFn_succ, rightMul_cons, ih hb' (x * w 0) (fun i ↦ w i.succ), mul_assoc,
        lift_permWord_one_head hb']
      rfl

private lemma lift_permWord_embedMiddle {i m r : ℕ} (hm : 0 < m)
    (σ : Perm (Fin m)) (v : Fin (i + m + r) → A) :
    lift v (permWord (by omega : 0 < i + m + r) (embedMiddle i r σ)) =
      rightMul
        (leftMul (List.ofFn (fun t : Fin i ↦ v ⟨t.1, by omega⟩))
          (lift (fun t : Fin m ↦ v (middleEmb i m r t)) (permWord hm σ)))
        (List.ofFn (fun t : Fin r ↦ v ⟨i + m + t.1, by omega⟩)) := by
  have hperm : ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → A) (τ : Perm (Fin k)),
      lift f (permWord hk τ) = lift (f ∘ τ) (permWord hk 1) := by
    intro k hk f τ
    rw [permWord_def, permWord_def]
    have h : ofFin hk (⇑τ) = FreeSemigroup.map (⇑τ) (ofFin hk (⇑(1 : Perm (Fin k)))) := by
      rw [FreeSemigroup.map_ofFin]; rfl
    rw [h]
    exact DFunLike.congr_fun
      (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
        (lift f).comp (FreeSemigroup.map (⇑τ)) = lift (f ∘ τ)) _
  rw [hperm _ v (embedMiddle i r σ), hperm hm _ σ]
  have hsplit_r : lift (v ∘ ⇑(embedMiddle i r σ)) (permWord (by omega : 0 < i + m + r) 1) =
      rightMul (lift (fun t : Fin (i + m) ↦ v (embedMiddle i r σ ⟨t.1, by omega⟩))
        (permWord (by omega : 0 < i + m) 1))
        (List.ofFn (fun t : Fin r ↦ v ⟨i + m + t.1, by omega⟩)) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp only [List.ofFn_zero, rightMul_nil]; rfl
    · have hr : 0 < r := Nat.pos_of_ne_zero hr0
      rw [lift_permWord_split (by omega : 0 < i + m) hr, rightMul_ofFn_eq_lift hr]
      congr 1
      refine congrArg (fun g ↦ lift g _) (funext fun t ↦ ?_)
      simp only [Function.comp_apply]
      rw [embedMiddle_apply_ge σ (by simp)]
  rw [hsplit_r]
  congr 1
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [List.ofFn_zero, leftMul_nil]
    have h0m : m = 0 + m := (Nat.zero_add m).symm
    have hc := lift_permWord_finCongr hm h0m
      (fun t : Fin (0 + m) ↦ v (embedMiddle 0 r σ ⟨t.1, by omega⟩)) 1
    have hone : (finCongr h0m).permCongr (1 : Perm (Fin m)) = 1 := by ext x; simp
    rw [hone] at hc
    rw [← hc]
    refine congrArg (fun f ↦ lift f _) (funext fun t ↦ ?_)
    have ht : (⟨(finCongr h0m t).1, by omega⟩ : Fin (0 + m + r)) = middleEmb 0 m r t :=
      Fin.ext (by simp)
    simp only [Function.comp_apply, ht, embedMiddle_apply_middle]
  · have hi : 0 < i := Nat.pos_of_ne_zero hi0
    rw [lift_permWord_split hi hm, leftMul_ofFn_eq_lift hi]
    congr 1
    · refine congrArg (fun f ↦ lift f _) (funext fun t ↦ ?_)
      rw [embedMiddle_apply_lt σ t.isLt]
    · refine congrArg (fun f ↦ lift f _) (funext fun t ↦ ?_)
      have ht : (⟨i + t.1, by omega⟩ : Fin (i + m + r)) = middleEmb i m r t := Fin.ext rfl
      simp only [Function.comp_apply, ht, embedMiddle_apply_middle]

private lemma sandwich_eval_qPermPolyNat_eq_zero_iff {i m r : ℕ} (hm : 0 < m) (q : F)
    (σ : Perm (Fin m)) :
    SatisfiesQPermId F A (by omega : 0 < i + m + r) q (embedMiddle i r σ) ↔
      ∀ (u w : List A), u.length = i → w.length = r → ∀ v : ℕ → A,
        rightMul (leftMul u (eval (R := F) v (qPermPolyNat F hm q σ))) w = 0 := by
  have heval_nat : ∀ v : ℕ → A,
      eval (R := F) v (qPermPolyNat F hm q σ) =
        lift (fun t : Fin m ↦ v t.1) (permWord hm 1) -
          q • lift (fun t : Fin m ↦ v t.1) (permWord hm σ) := fun v ↦ by
    rw [qPermPolyNat_def, NonUnitalFreeAlgebra.eval_rename_apply, eval_qPermPoly]; rfl
  constructor
  · intro hsat u w hu hw v
    have hsat' := (satisfiesQPermId_iff_eval_eq (by omega : 0 < i + m + r) q
      (embedMiddle i r σ)).mp hsat
    let f : Fin (i + m + r) → A := fun t ↦
      if h1 : t.1 < i then u[t.1]'(by omega)
      else if h2 : t.1 < i + m then v (t.1 - i)
      else w[t.1 - (i + m)]'(by omega)
    have hf_u : List.ofFn (fun t : Fin i ↦ f ⟨t.1, by omega⟩) = u := by
      apply List.ext_getElem (by simp [hu])
      intro k hk _; simp [f]
    have hf_m : (fun t : Fin m ↦ f (middleEmb i m r t)) = fun t : Fin m ↦ v t.1 := by
      ext t; simp [f, show ¬ i + t.1 < i by omega, show i + t.1 < i + m by have := t.isLt; omega]
    have hf_w : List.ofFn (fun t : Fin r ↦ f ⟨i + m + t.1, by omega⟩) = w := by
      apply List.ext_getElem (by simp [hw])
      intro k hk _
      simp [f, show ¬ i + m + k < i by omega]
    have hspec := hsat' f
    have h1 := lift_permWord_embedMiddle (i := i) (r := r) hm 1 f
    rw [embedMiddle_one, hf_u, hf_m, hf_w] at h1
    have h2 := lift_permWord_embedMiddle (i := i) (r := r) hm σ f
    rw [hf_u, hf_m, hf_w] at h2
    rw [heval_nat, leftMul_sub, leftMul_smul, rightMul_sub, rightMul_smul, sub_eq_zero, ← h1, ← h2]
    exact hspec
  · intro hsand
    rw [satisfiesQPermId_iff_eval_eq]
    intro f
    have h1 := lift_permWord_embedMiddle (i := i) (r := r) hm 1 f
    rw [embedMiddle_one] at h1
    have h2 := lift_permWord_embedMiddle (i := i) (r := r) hm σ f
    let v : ℕ → A := fun k ↦ if hk : k < m then f (middleEmb i m r ⟨k, hk⟩) else 0
    have hv : (fun t : Fin m ↦ v t.1) = fun t : Fin m ↦ f (middleEmb i m r t) := by
      ext t; simp [v, t.isLt]
    have h0 := hsand (List.ofFn (fun t : Fin i ↦ f ⟨t.1, by omega⟩))
      (List.ofFn (fun t : Fin r ↦ f ⟨i + m + t.1, by omega⟩)) (by simp) (by simp) v
    rw [heval_nat, hv, leftMul_sub, leftMul_smul, rightMul_sub, rightMul_smul,
      sub_eq_zero, ← h1, ← h2] at h0
    exact h0

/-- Theorem `thm:general sigma` (`main.tex:541-563`, repaired degree bound `i + middleCommDeg m
σ_mid + r`): if `A` satisfies `f_{embedMiddle i r σ_mid}` (`2 ≤ m`, `σ_mid` fixes neither `0` nor
`m - 1`), then for every `m' ≥ middleCommDeg m σ_mid` and every `τ_mid : Perm (Fin m')`, `A`
satisfies `f_{embedMiddle i r τ_mid}`. -/
theorem general_sigma_embedMiddle {i m r : ℕ} (hm2 : 2 ≤ m) {σ_mid : Perm (Fin m)}
    (hσ0 : σ_mid ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hσlast : σ_mid ⟨m - 1, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hA : SatisfiesPermId F A (by omega : 0 < i + m + r) (embedMiddle i r σ_mid))
    {m' : ℕ} (hm' : middleCommDeg m σ_mid ≤ m') (τ_mid : Perm (Fin m')) :
    SatisfiesPermId F A (by have := middleCommDeg_ge_two m σ_mid; omega : 0 < i + m' + r)
      (embedMiddle i r τ_mid) := by
  have hm : 0 < m := by omega
  have hm'2 : 2 ≤ m' := (middleCommDeg_ge_two m σ_mid).trans hm'
  have hm'0 : 0 < m' := by omega
  let I : NonUnitalTIdeal F ℕ := nonUnitalTIdealSpan F {permPolyNat F hm σ_mid}
  have hQ : SatisfiesPermId F (FreeQuotient I) hm σ_mid :=
    (satisfiesPermId_freeQuotient_iff hm σ_mid).mpr (subset_nonUnitalTIdealSpan rfl)
  have hec : IsEventuallyCommutativeDeg F (FreeQuotient I) m' :=
    isEventuallyCommutativeDeg_mono hm'
      (isEventuallyCommutativeDeg_middleCommDeg hm2 hQ hσ0 hσlast)
  have hτ_mem : permPolyNat F hm'0 τ_mid ∈ I :=
    (satisfiesPermId_freeQuotient_iff hm'0 τ_mid).mp
      (isEventuallyCommutativeDeg_satisfiesPermId hec τ_mid)
  have hA1 : SatisfiesQPermId F A (by omega : 0 < i + m + r) 1 (embedMiddle i r σ_mid) :=
    (satisfiesQPermId_one _ _).mpr hA
  have hsand := (sandwich_eval_qPermPolyNat_eq_zero_iff hm 1 σ_mid).mp hA1
  rw [← satisfiesQPermId_one]
  refine (sandwich_eval_qPermPolyNat_eq_zero_iff hm'0 1 τ_mid).mpr fun u w hu hw v ↦ ?_
  rw [qPermPolyNat_one]
  refine sandwich_mem_nonUnitalTIdealSpan (g₀ := permPolyNat F hm σ_mid) ?_ hτ_mem u w hu hw v
  intro u' w' hu' hw' v'
  simpa [qPermPolyNat_one] using hsand u' w' hu' hw' v'

/-- Theorem `thm:general sigma` (`main.tex:541-563`, raw `Fin n` formulation with repaired degree
bound `i + middleCommDeg (j - i) + (n - j)`): if `σ : Perm (Fin n)` fixes `< i` and `≥ j`
(`i + 2 ≤ j ≤ n`), `σ i ≠ i`, `σ (j - 1) ≠ j - 1`, and `A` satisfies `f_σ`, then for every
`k ≥ i + max (2 * (j - i) - 3) (j - i + 2) + (n - j)` and every `τ : Perm (Fin k)` fixing `< i`
and `≥ k - (n - j)`, `A` satisfies `f_τ`. -/
theorem general_sigma {n i j : ℕ} (hij : i + 2 ≤ j) (hjn : j ≤ n) {σ : Perm (Fin n)}
    (hL : ∀ x : Fin n, x.1 < i → σ x = x)
    (hR : ∀ x : Fin n, j ≤ x.1 → σ x = x)
    (hσi : σ ⟨i, by omega⟩ ≠ ⟨i, by omega⟩)
    (hσj : σ ⟨j - 1, by omega⟩ ≠ ⟨j - 1, by omega⟩)
    (hA : SatisfiesPermId F A (by omega : 0 < n) σ)
    {k : ℕ} (hk : i + max (2 * (j - i) - 3) (j - i + 2) + (n - j) ≤ k)
    {τ : Perm (Fin k)}
    (hτL : ∀ x : Fin k, x.1 < i → τ x = x)
    (hτR : ∀ x : Fin k, k - (n - j) ≤ x.1 → τ x = x) :
    SatisfiesPermId F A (by omega : 0 < k) τ := by
  have hcast_n : i + (j - i) + (n - j) = n := by omega
  let σ' : Perm (Fin (i + (j - i) + (n - j))) := (finCongr hcast_n).symm.permCongr σ
  have hA' : SatisfiesPermId F A (by omega : 0 < i + (j - i) + (n - j)) σ' := by
    rw [satisfiesPermId_iff_eval_eq]
    intro v
    have h := (satisfiesPermId_iff_eval_eq (by omega : 0 < n) σ).mp hA (v ∘ (finCongr hcast_n).symm)
    rw [lift_permWord_finCongr_symm (by omega : 0 < n) hcast_n v 1,
      lift_permWord_finCongr_symm (by omega : 0 < n) hcast_n v σ] at h
    have hone : (finCongr hcast_n).symm.permCongr (1 : Perm (Fin n)) = 1 := by ext x; simp
    rwa [hone] at h
  obtain ⟨σ_mid, hσ_mid⟩ := exists_embedMiddle_of_fixes (σ := σ')
    (fun x hx ↦ by
      simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hL (finCongr hcast_n x) (by simpa using hx)
      rw [hfix, Equiv.symm_apply_apply])
    (fun x hx ↦ by
      simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hR (finCongr hcast_n x) (by simp; omega)
      rw [hfix, Equiv.symm_apply_apply])
  have hσ_mid0 : σ_mid ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro h0; apply hσi
    have h1 := congrArg (fun p : Perm (Fin (i + (j - i) + (n - j))) ↦
      p (middleEmb i (j - i) (n - j) ⟨0, by omega⟩)) hσ_mid
    rw [embedMiddle_apply_middle, h0] at h1
    have h2 := congrArg (finCongr hcast_n) h1.symm
    simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h2
    have hm0 : finCongr hcast_n (middleEmb i (j - i) (n - j) ⟨0, by omega⟩) = ⟨i, by omega⟩ :=
      Fin.ext (by simp)
    rwa [hm0] at h2
  have hσ_midlast : σ_mid ⟨j - i - 1, by omega⟩ ≠ ⟨j - i - 1, by omega⟩ := by
    intro h0; apply hσj
    have h1 := congrArg (fun p : Perm (Fin (i + (j - i) + (n - j))) ↦
      p (middleEmb i (j - i) (n - j) ⟨j - i - 1, by omega⟩)) hσ_mid
    rw [embedMiddle_apply_middle, h0] at h1
    have h2 := congrArg (finCongr hcast_n) h1.symm
    simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h2
    have hml : finCongr hcast_n (middleEmb i (j - i) (n - j) ⟨j - i - 1, by omega⟩) =
        ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
    rwa [hml] at h2
  have hcast_k : i + (k - i - (n - j)) + (n - j) = k := by omega
  let τ' : Perm (Fin (i + (k - i - (n - j)) + (n - j))) := (finCongr hcast_k).symm.permCongr τ
  obtain ⟨τ_mid, hτ_mid⟩ := exists_embedMiddle_of_fixes (σ := τ')
    (fun x hx ↦ by
      simp only [τ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hτL (finCongr hcast_k x) (by simpa using hx)
      rw [hfix, Equiv.symm_apply_apply])
    (fun x hx ↦ by
      simp only [τ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hτR (finCongr hcast_k x) (by simp; omega)
      rw [hfix, Equiv.symm_apply_apply])
  have hdeg : middleCommDeg (j - i) σ_mid ≤ k - i - (n - j) := by
    unfold middleCommDeg; split_ifs <;> omega
  have hres := general_sigma_embedMiddle (by omega : 2 ≤ j - i) hσ_mid0 hσ_midlast
    (hσ_mid ▸ hA') hdeg τ_mid
  rw [hτ_mid] at hres
  rw [satisfiesPermId_iff_eval_eq]
  intro v
  have h := (satisfiesPermId_iff_eval_eq (by omega : 0 < i + (k - i - (n - j)) + (n - j)) τ').mp
    hres (v ∘ finCongr hcast_k)
  rw [lift_permWord_finCongr (by omega : 0 < i + (k - i - (n - j)) + (n - j)) hcast_k v 1,
    lift_permWord_finCongr (by omega : 0 < i + (k - i - (n - j)) + (n - j)) hcast_k v τ'] at h
  have hone : (finCongr hcast_k).permCongr
      (1 : Perm (Fin (i + (k - i - (n - j)) + (n - j)))) = 1 := by ext x; simp
  have hτ_eq : (finCongr hcast_k).permCongr τ' = τ := by
    ext x; simp [τ', Equiv.permCongr_apply]
  rwa [hone, hτ_eq] at h

end SandwichAndGeneral

/-! ### 3. The Case `q ≠ 1`: Power Nilpotency, Eventual Commutativity, and Theorem `thm:nil` -/

section QNeOne

variable {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

/-- Repeated multiplication of a single element `x` `n` times (`n > 0`): `lift (fun _ ↦ x)
(permWord hn 1)` is invariant under any permutation `σ : Perm (Fin n)`. -/
theorem lift_const_permWord {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (x : A) :
    lift (fun _ : Fin n ↦ x) (permWord hn σ) = lift (fun _ : Fin n ↦ x) (permWord hn 1) := by
  rw [permWord_def, permWord_def]
  have h : ofFin hn (⇑σ) = FreeSemigroup.map (⇑σ) (ofFin hn (⇑(1 : Perm (Fin n)))) := by
    rw [FreeSemigroup.map_ofFin]; rfl
  rw [h]
  exact DFunLike.congr_fun
    (FreeSemigroup.hom_ext (funext fun _ ↦ by simp) :
      (lift (fun _ : Fin n ↦ x)).comp (FreeSemigroup.map (⇑σ)) = lift (fun _ : Fin n ↦ x)) _

/-- Single-variable nilpotency (`main.tex:571`): over a field `F`, if `A` satisfies `x_1⋯x_n =
q x_σ` with `q ≠ 1`, then `x^n = 0` for every `x : A`. -/
theorem lift_const_eq_zero_of_satisfiesQPermId {K : Type*} [Field K]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (hn : 0 < n) {q : K} (hq : q ≠ 1) {σ : Perm (Fin n)}
    (hA : SatisfiesQPermId K A hn q σ) (x : A) :
    lift (fun _ : Fin n ↦ x) (permWord hn 1) = 0 := by
  have h := (satisfiesQPermId_iff_eval_eq hn q σ).mp hA (fun _ ↦ x)
  rw [lift_const_permWord hn σ x] at h
  have hsub : (1 - q) • lift (fun _ : Fin n ↦ x) (permWord hn 1) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]; exact h
  have hne : (1 : K) - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have := congrArg ((1 - q)⁻¹ • ·) hsub
  simpa [smul_smul, inv_mul_cancel₀ hne] using this

private lemma lift_upd_pw' {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (x : Fin n → A) (z : A) :
    lift (Function.update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permWord hn σ) =
      z * lift x (permWord hn σ) := by
  rcases n with _ | m
  · omega
  · rw [permWord_def]
    rcases m with _ | m'
    · simp [FreeSemigroup.ofFin_one]
    · rw [lift_ofFin_succ _ (Nat.succ_pos m'), lift_ofFin_succ _ (Nat.succ_pos m')]
      have h0 : σ 0 = σ ⟨0, hn⟩ := rfl
      rw [h0, Function.update_self, mul_assoc]
      congr 1; congr 1
      have htail : ∀ k : Fin (m' + 1),
          Function.update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩)) (σ k.succ) = x (σ k.succ) := fun k ↦
        Function.update_of_ne (fun h ↦ Fin.succ_ne_zero k (σ.injective h)) _ _
      have hmap : ∀ (w : Fin (m' + 2) → A),
          lift w (ofFin (Nat.succ_pos m') (⇑σ ∘ Fin.succ)) =
            lift (fun k : Fin (m' + 1) ↦ w (σ k.succ))
              (ofFin (Nat.succ_pos m') (⇑(1 : Perm (Fin (m' + 1))))) := fun w ↦ by
        have hm1 : ofFin (Nat.succ_pos m') (⇑σ ∘ Fin.succ) =
            FreeSemigroup.map (fun k : Fin (m' + 1) ↦ σ k.succ)
              (ofFin (Nat.succ_pos m') (⇑(1 : Perm (Fin (m' + 1))))) := by
          rw [FreeSemigroup.map_ofFin]; rfl
        rw [hm1]
        exact DFunLike.congr_fun
          (FreeSemigroup.hom_ext (funext fun k ↦ by simp) :
            (lift w).comp (FreeSemigroup.map _) = lift _) _
      rw [hmap, hmap]
      exact congrArg (fun g ↦ lift g _) (funext htail)

/-- `q`-weighted left Latyshev insertion (`main.tex:575-577`): the `q`-terms cancel identically,
yielding the unweighted (`q = 1`) insertion identity `z x_0⋯x_{n-1} = x_0⋯(z x_{σ(0)})⋯x_{n-1}`. -/
theorem q_latyshev_left_insert {n : ℕ} {hn : 0 < n} {q : F} {σ : Perm (Fin n)}
    (hσ : SatisfiesQPermId F A hn q σ) (z : A) (x : Fin n → A) :
    z * lift x (permWord hn 1) =
      lift (Function.update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩))) (permWord hn 1) := by
  have h1 := (satisfiesQPermId_iff_eval_eq hn q σ).mp hσ x
  have h2 := (satisfiesQPermId_iff_eval_eq hn q σ).mp hσ
    (Function.update x (σ ⟨0, hn⟩) (z * x (σ ⟨0, hn⟩)))
  rw [h1, h2, lift_upd_pw' hn σ x z, mul_smul_comm]

/-- `q`-weighted left Latyshev swap (`main.tex:575-577`). -/
theorem q_latyshev_left_swap {n : ℕ} {hn : 0 < n} {q : F} {σ : Perm (Fin n)}
    (hσ : SatisfiesQPermId F A hn q σ) (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (y₁ y₂ : A) (x : Fin n → A) :
    y₁ * y₂ * lift x (permWord hn 1) = y₂ * y₁ * lift x (permWord hn 1) := by
  have hh : ∀ (u : Fin n → A) (a : A), a * lift u (permWord hn 1) =
      lift (Function.update u ⟨0, hn⟩ (a * u ⟨0, hn⟩)) (permWord hn 1) := fun u a ↦ by
    simpa using (lift_upd_pw' hn 1 u a).symm
  have hL : y₁ * y₂ * lift x (permWord hn 1) =
      lift (Function.update (Function.update x ⟨0, hn⟩ (y₂ * x ⟨0, hn⟩))
        (σ ⟨0, hn⟩) (y₁ * x (σ ⟨0, hn⟩))) (permWord hn 1) := by
    rw [mul_assoc, hh x y₂, q_latyshev_left_insert hσ y₁]
    rw [Function.update_of_ne hσ0]
  have hR : y₂ * y₁ * lift x (permWord hn 1) =
      lift (Function.update (Function.update x (σ ⟨0, hn⟩) (y₁ * x (σ ⟨0, hn⟩)))
        ⟨0, hn⟩ (y₂ * x ⟨0, hn⟩)) (permWord hn 1) := by
    rw [mul_assoc, q_latyshev_left_insert hσ y₁, hh]
    rw [Function.update_of_ne hσ0.symm]
  rw [hL, hR, Function.update_comm hσ0.symm]

/-- `MulOpposite` duality for `SatisfiesQPermId`. -/
theorem satisfiesQPermId_op_iff {n : ℕ} (hn : 0 < n) (q : F) (σ : Perm (Fin n)) :
    SatisfiesQPermId F Aᵐᵒᵖ hn q (Fin.revPerm * σ * Fin.revPerm) ↔
      SatisfiesQPermId F A hn q σ := by
  have hop : ∀ (v : Fin n → A) (τ : Perm (Fin n)),
      lift (fun i ↦ op (v (Fin.revPerm i))) (permWord hn (Fin.revPerm * τ * Fin.revPerm)) =
        op (lift v (permWord hn τ)) := by
    intro v τ
    have hlist : ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → A),
        lift (fun i ↦ op (f (Fin.revPerm i))) (permWord hk 1) = op (lift f (permWord hk 1)) := by
      intro k hk f
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · simp [permWord_def, FreeSemigroup.ofFin_one]
        · have hk' : 0 < k := Nat.pos_of_ne_zero hk0
          have hlast : lift f (permWord (Nat.succ_pos k) 1) =
              lift (fun t : Fin k ↦ f t.castSucc) (permWord hk' 1) * f (Fin.last k) := by
            have hsp := lift_permWord_embedMiddle (i := k) (m := 1) (r := 0) (by omega)
              (1 : Perm (Fin 1)) (fun t : Fin (k + 1 + 0) ↦ f ⟨t.1, by omega⟩)
            simp only [embedMiddle_one, List.ofFn_zero, rightMul_nil] at hsp
            have h1 : lift (fun t : Fin 1 ↦ f ⟨(middleEmb k 1 0 t).1, by omega⟩)
                (permWord (by omega : 0 < 1) 1) = f (Fin.last k) := by
              simp only [permWord_def, FreeSemigroup.ofFin_one, FreeSemigroup.lift_of]
              rfl
            rw [h1, leftMul_ofFn_eq_lift hk'] at hsp
            exact hsp
          rw [hlast, MulOpposite.op_mul, ← ih hk' (fun t : Fin k ↦ f t.castSucc),
            lift_permWord_one_head hk']
          simp only [Fin.revPerm_apply, Fin.rev_zero]
          congr 1
          refine congrArg (fun g ↦ lift g _) (funext fun t ↦ ?_)
          simp only [Function.comp_apply]
          congr 2; apply Fin.ext; simp [Fin.val_rev]
    have hperm : ∀ {B : Type _} [NonUnitalRing B] (f : Fin n → B) (μ : Perm (Fin n)),
        lift f (permWord hn μ) = lift (f ∘ μ) (permWord hn 1) := fun f μ ↦ by
      rw [permWord_def, permWord_def]
      have h : ofFin hn (⇑μ) = FreeSemigroup.map (⇑μ) (ofFin hn (⇑(1 : Perm (Fin n)))) := by
        rw [FreeSemigroup.map_ofFin]; rfl
      rw [h]
      exact DFunLike.congr_fun
        (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
          (lift f).comp (FreeSemigroup.map (⇑μ)) = lift (f ∘ μ)) _
    rw [hperm (B := Aᵐᵒᵖ) _ (Fin.revPerm * τ * Fin.revPerm), hperm (B := A) v τ,
      ← hlist hn (v ∘ τ)]
    refine congrArg (fun g ↦ lift g _) (funext fun i ↦ ?_)
    simp
  rw [satisfiesQPermId_iff_eval_eq, satisfiesQPermId_iff_eval_eq]
  constructor
  · intro h v
    have hv := h (fun i ↦ op (v (Fin.revPerm i)))
    have h1 : (Fin.revPerm : Perm (Fin n)) * 1 * Fin.revPerm = 1 := by ext x; simp
    have hl := hop v 1; rw [h1] at hl
    have hr := hop v σ
    rw [hl, hr, ← MulOpposite.op_smul] at hv
    exact MulOpposite.op_injective hv
  · intro h v
    let v' : Fin n → A := fun i ↦ unop (v (Fin.revPerm i))
    have hv' : (fun i ↦ op (v' (Fin.revPerm i))) = v := funext fun i ↦ by simp [v']
    have h1 : (Fin.revPerm : Perm (Fin n)) * 1 * Fin.revPerm = 1 := by ext x; simp
    have hl := hop v' 1; rw [h1, hv'] at hl
    have hr := hop v' σ; rw [hv'] at hr
    rw [hl, hr, ← MulOpposite.op_smul, h v']

private lemma firstBlock_le_permSubgroup_of_satisfiesQPermId
    {B : Type*} [NonUnitalRing B] [Module F B] [IsScalarTower F B B] [SMulCommClass F B B]
    {n : ℕ} (hn2 : 2 ≤ n) {q : F} {σ : Perm (Fin n)}
    (hσ : SatisfiesQPermId F B (by omega : 0 < n) q σ)
    (hσ0 : σ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩) :
    firstBlockSubgroup (2 * n + 1) (n + 1) ≤ permSubgroup F B (by omega : 0 < 2 * n + 1) := by
  have hn : 0 < n := by omega
  refine firstBlockSubgroup_le_of_adj_swaps (by omega) fun i hi ↦ ?_
  rw [mem_permSubgroup_iff, satisfiesPermId_iff_eval_eq]
  intro v
  have hmid_eq :
      lift (fun t : Fin (2 + n) ↦ v ⟨i + t.1, by omega⟩) (permWord (by omega : 0 < 2 + n) 1) =
      lift (fun t : Fin (2 + n) ↦ v ⟨i + t.1, by omega⟩)
        (permWord (by omega : 0 < 2 + n)
          (viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n))) := by
    have hdecomp : ∀ (f : Fin (2 + n) → B),
        lift f (permWord (by omega : 0 < 2 + n) 1) =
          f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
            lift (fun t : Fin n ↦ f ⟨2 + t.1, by omega⟩) (permWord hn 1) := fun f ↦ by
      rw [lift_permWord_split (by omega : 0 < 2) hn f]
      congr 1
    have hperm : lift (fun t : Fin (2 + n) ↦ v ⟨i + t.1, by omega⟩)
          (permWord (by omega : 0 < 2 + n)
            (viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n))) =
        lift ((fun t : Fin (2 + n) ↦ v ⟨i + t.1, by omega⟩) ∘
          ⇑(viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n)))
          (permWord (by omega : 0 < 2 + n) 1) := by
      rw [permWord_def, permWord_def]
      have hm1 : ofFin (by omega : 0 < 2 + n)
            (⇑(viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n))) =
          FreeSemigroup.map (⇑(viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n)))
            (ofFin (by omega : 0 < 2 + n) (⇑(1 : Perm (Fin (2 + n))))) := by
        rw [FreeSemigroup.map_ofFin]; rfl
      rw [hm1]
      exact DFunLike.congr_fun
        (FreeSemigroup.hom_ext (funext fun x ↦ by simp) :
          (lift _).comp (FreeSemigroup.map _) = lift _) _
    rw [hperm, hdecomp, hdecomp]
    have h0 : viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n) ⟨0, by omega⟩ =
        ⟨1, by omega⟩ := by
      have : (⟨0, by omega⟩ : Fin (2 + n)) = Fin.castAddEmb n 0 := Fin.ext (by simp)
      rw [this, viaEmbedding_apply]; apply Fin.ext; simp
    have h1' : viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n) ⟨1, by omega⟩ =
        ⟨0, by omega⟩ := by
      have : (⟨1, by omega⟩ : Fin (2 + n)) = Fin.castAddEmb n 1 := Fin.ext (by simp)
      rw [this, viaEmbedding_apply]; apply Fin.ext; simp
    have htail : ∀ t : Fin n,
        viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n) ⟨2 + t.1, by omega⟩ =
          ⟨2 + t.1, by omega⟩ := fun t ↦ by
      refine viaEmbedding_apply_of_notMem _ _ _ ?_
      rintro ⟨y, hy⟩; have hv := congrArg Fin.val hy; simp at hv; have := y.isLt; omega
    simp only [Function.comp_apply, h0, h1', htail]
    exact q_latyshev_left_swap hσ hσ0 (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)
      (fun t : Fin n ↦ v ⟨i + (2 + t.1), by omega⟩)
  have hcast : i + (2 + n) + (n - 1 - i) = 2 * n + 1 := by omega
  have hemb_eq : (finCongr hcast).permCongr
      (embedMiddle i (n - 1 - i) (viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n))) =
      swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
    ext x
    simp only [Equiv.permCongr_apply, finCongr_symm]
    by_cases hx0 : x = ⟨i, by omega⟩
    · subst hx0
      have hm0 : (finCongr hcast.symm) ⟨i, by omega⟩ =
          middleEmb i (2 + n) (n - 1 - i) (Fin.castAddEmb n 0) := Fin.ext (by simp)
      rw [hm0, embedMiddle_apply_middle, viaEmbedding_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_left]; simp
    · by_cases hx1 : x = ⟨i + 1, by omega⟩
      · subst hx1
        have hm1 : (finCongr hcast.symm) ⟨i + 1, by omega⟩ =
            middleEmb i (2 + n) (n - 1 - i) (Fin.castAddEmb n 1) := Fin.ext (by simp)
        rw [hm1, embedMiddle_apply_middle, viaEmbedding_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_right]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1]
        by_cases hlt : x.1 < i
        · rw [embedMiddle_apply_lt _ (by simpa using hlt)]; simp
        · by_cases hge : i + (2 + n) ≤ x.1
          · rw [embedMiddle_apply_ge _ (by simp; omega)]; simp
          · have hm' : (finCongr hcast.symm) x =
                middleEmb i (2 + n) (n - 1 - i) ⟨x.1 - i, by omega⟩ := Fin.ext (by simp; omega)
            rw [hm', embedMiddle_apply_middle, viaEmbedding_apply_of_notMem _ _ _ (by
              rintro ⟨y, hy⟩; have hv := congrArg Fin.val hy; simp at hv
              have hy2 := y.isLt
              rcases (by omega : x.1 = i ∨ x.1 = i + 1) with he | he
              · exact hx0 (Fin.ext he)
              · exact hx1 (Fin.ext he))]
            simp; omega
  have h1_c := lift_permWord_embedMiddle (i := i) (m := 2 + n) (r := n - 1 - i) (by omega)
    (1 : Perm (Fin (2 + n))) (v ∘ finCongr hcast)
  have h2_c := lift_permWord_embedMiddle (i := i) (m := 2 + n) (r := n - 1 - i) (by omega)
    (viaEmbedding (swap (0 : Fin 2) 1) (Fin.castAddEmb n)) (v ∘ finCongr hcast)
  have hone : (finCongr hcast).permCongr (1 : Perm (Fin (i + (2 + n) + (n - 1 - i)))) = 1 := by
    ext x; simp
  rw [embedMiddle_one, lift_permWord_finCongr (by omega) hcast v 1, hone] at h1_c
  rw [lift_permWord_finCongr (by omega) hcast v _, hemb_eq] at h2_c
  rw [h1_c, h2_c]
  congr 1; congr 1

/-- `q`-weighted eventual commutativity Lemma (`main.tex:579-580`): for ANY `q : F`, if `A`
satisfies `x_1⋯x_n = q x_σ` where `σ` fixes neither `0` nor `n - 1`, then `A` is eventually
commutative of degree `2 * n + 1` (and hence eventually commutative). -/
theorem isEventuallyCommutativeDeg_of_satisfiesQPermId {n : ℕ} {hn : 0 < n} {q : F}
    {σ : Perm (Fin n)} (hσ : SatisfiesQPermId F A hn q σ)
    (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hσlast : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    IsEventuallyCommutativeDeg F A (2 * n + 1) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact hσ0 (Subsingleton.elim _ _)
  have hfirst : firstBlockSubgroup (2 * n + 1) (n + 1) ≤
      permSubgroup F A (by omega : 0 < 2 * n + 1) :=
    firstBlock_le_permSubgroup_of_satisfiesQPermId hn2 hσ hσ0
  have hlast : lastBlockSubgroup (2 * n + 1) (n + 1) ≤
      permSubgroup F A (by omega : 0 < 2 * n + 1) := by
    let σop : Perm (Fin n) := Fin.revPerm * σ * Fin.revPerm
    have hσop : SatisfiesQPermId F Aᵐᵒᵖ hn q σop := (satisfiesQPermId_op_iff hn q σ).mpr hσ
    have h0 : Fin.revPerm (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext (by simp [Fin.val_rev])
    have hσop0 : σop ⟨0, hn⟩ ≠ ⟨0, hn⟩ := by
      intro heq; apply hσlast
      have := congrArg Fin.revPerm heq
      simpa [σop, Equiv.Perm.mul_apply, h0] using this
    have hfirst_op := firstBlock_le_permSubgroup_of_satisfiesQPermId hn2 hσop hσop0
    intro τ hτ
    rw [mem_permSubgroup_iff, ← satisfiesPermId_op_iff (by omega : 0 < 2 * n + 1)]
    refine (mem_permSubgroup_iff _).mp (hfirst_op (mem_firstBlockSubgroup.mpr fun x hx ↦ ?_))
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [(mem_lastBlockSubgroup.mp hτ) (Fin.rev x) (by rw [Fin.val_rev]; omega), Fin.rev_rev]
  have hle : blockGenSubgroup (2 * n + 1) (n + 1) (n + 1) ≤
      permSubgroup F A (by omega : 0 < 2 * n + 1) :=
    blockGenSubgroup_le_iff.mpr ⟨hfirst, hlast⟩
  rw [blockGenSubgroup_eq_top_of_lt_add (by omega : 2 * n + 1 < (n + 1) + (n + 1)),
    top_le_iff] at hle
  exact (isEventuallyCommutativeDeg_iff_permSubgroup_eq_top (by omega : 2 ≤ 2 * n + 1)).mpr hle

/-- Unbounded eventual commutativity Lemma (`main.tex:579-580`). -/
theorem isEventuallyCommutative_of_satisfiesQPermId {n : ℕ} {hn : 0 < n} {q : F}
    {σ : Perm (Fin n)} (hσ : SatisfiesQPermId F A hn q σ)
    (hσ0 : σ ⟨0, hn⟩ ≠ ⟨0, hn⟩)
    (hσlast : σ ⟨n - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩) :
    IsEventuallyCommutative F A :=
  isEventuallyCommutative_iff.mpr
    ⟨2 * n + 1, isEventuallyCommutativeDeg_of_satisfiesQPermId hσ hσ0 hσlast⟩

/-- `q`-weighted General Lemma (`main.tex:584-586`, repaired degree bound `i + (2 * m + 1) + r`):
for ANY `q : F`, if `A` satisfies `x_1⋯x_n = q x_{embedMiddle i r σ_mid}` (`2 ≤ m`, `σ_mid` fixes
neither `0` nor `m - 1`), then for every `m' ≥ 2 * m + 1` and every `τ_mid : Perm (Fin m')`,
`A` satisfies the UNWEIGHTED identity `f_{embedMiddle i r τ_mid}` (`q = 1`). -/
theorem q_general_sigma_embedMiddle {i m r : ℕ} (hm2 : 2 ≤ m) {q : F} {σ_mid : Perm (Fin m)}
    (hσ0 : σ_mid ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hσlast : σ_mid ⟨m - 1, by omega⟩ ≠ ⟨m - 1, by omega⟩)
    (hA : SatisfiesQPermId F A (by omega : 0 < i + m + r) q (embedMiddle i r σ_mid))
    {m' : ℕ} (hm' : 2 * m + 1 ≤ m') (τ_mid : Perm (Fin m')) :
    SatisfiesPermId F A (by omega : 0 < i + m' + r) (embedMiddle i r τ_mid) := by
  have hm : 0 < m := by omega
  have hm'0 : 0 < m' := by omega
  let I : NonUnitalTIdeal F ℕ := nonUnitalTIdealSpan F {qPermPolyNat F hm q σ_mid}
  have hQ : SatisfiesQPermId F (FreeQuotient I) hm q σ_mid :=
    (satisfiesQPermId_freeQuotient_iff hm q σ_mid).mpr (subset_nonUnitalTIdealSpan rfl)
  have hec : IsEventuallyCommutativeDeg F (FreeQuotient I) m' :=
    isEventuallyCommutativeDeg_mono hm'
      (isEventuallyCommutativeDeg_of_satisfiesQPermId hQ hσ0 hσlast)
  have hτ_mem : permPolyNat F hm'0 τ_mid ∈ I :=
    (satisfiesPermId_freeQuotient_iff hm'0 τ_mid).mp
      (isEventuallyCommutativeDeg_satisfiesPermId hec τ_mid)
  have hsand := (sandwich_eval_qPermPolyNat_eq_zero_iff hm q σ_mid).mp hA
  rw [← satisfiesQPermId_one]
  refine (sandwich_eval_qPermPolyNat_eq_zero_iff hm'0 1 τ_mid).mpr fun u w hu hw v ↦ ?_
  rw [qPermPolyNat_one]
  exact sandwich_mem_nonUnitalTIdealSpan (g₀ := qPermPolyNat F hm q σ_mid) hsand hτ_mem u w hu hw v

/-- Raw `Fin n` version of the `q`-weighted General Lemma (`main.tex:584-586`, repaired degree
bound `i + (2 * (j - i) + 1) + (n - j)`). -/
theorem q_general_sigma {n i j : ℕ} (hij : i + 2 ≤ j) (hjn : j ≤ n) {q : F} {σ : Perm (Fin n)}
    (hL : ∀ x : Fin n, x.1 < i → σ x = x)
    (hR : ∀ x : Fin n, j ≤ x.1 → σ x = x)
    (hσi : σ ⟨i, by omega⟩ ≠ ⟨i, by omega⟩)
    (hσj : σ ⟨j - 1, by omega⟩ ≠ ⟨j - 1, by omega⟩)
    (hA : SatisfiesQPermId F A (by omega : 0 < n) q σ)
    {k : ℕ} (hk : i + (2 * (j - i) + 1) + (n - j) ≤ k)
    {τ : Perm (Fin k)}
    (hτL : ∀ x : Fin k, x.1 < i → τ x = x)
    (hτR : ∀ x : Fin k, k - (n - j) ≤ x.1 → τ x = x) :
    SatisfiesPermId F A (by omega : 0 < k) τ := by
  have hcast_n : i + (j - i) + (n - j) = n := by omega
  let σ' : Perm (Fin (i + (j - i) + (n - j))) := (finCongr hcast_n).symm.permCongr σ
  have hA' : SatisfiesQPermId F A (by omega : 0 < i + (j - i) + (n - j)) q σ' := by
    rw [satisfiesQPermId_iff_eval_eq]
    intro v
    have h := (satisfiesQPermId_iff_eval_eq (by omega : 0 < n) q σ).mp hA
      (v ∘ (finCongr hcast_n).symm)
    rw [lift_permWord_finCongr_symm (by omega : 0 < n) hcast_n v 1,
      lift_permWord_finCongr_symm (by omega : 0 < n) hcast_n v σ] at h
    have hone : (finCongr hcast_n).symm.permCongr (1 : Perm (Fin n)) = 1 := by ext x; simp
    rwa [hone] at h
  obtain ⟨σ_mid, hσ_mid⟩ := exists_embedMiddle_of_fixes (σ := σ')
    (fun x hx ↦ by
      simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hL (finCongr hcast_n x) (by simpa using hx)
      rw [hfix, Equiv.symm_apply_apply])
    (fun x hx ↦ by
      simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hR (finCongr hcast_n x) (by simp; omega)
      rw [hfix, Equiv.symm_apply_apply])
  have hσ_mid0 : σ_mid ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro h0; apply hσi
    have h1 := congrArg (fun p : Perm (Fin (i + (j - i) + (n - j))) ↦
      p (middleEmb i (j - i) (n - j) ⟨0, by omega⟩)) hσ_mid
    rw [embedMiddle_apply_middle, h0] at h1
    have h2 := congrArg (finCongr hcast_n) h1.symm
    simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h2
    have hm0 : finCongr hcast_n (middleEmb i (j - i) (n - j) ⟨0, by omega⟩) = ⟨i, by omega⟩ :=
      Fin.ext (by simp)
    rwa [hm0] at h2
  have hσ_midlast : σ_mid ⟨j - i - 1, by omega⟩ ≠ ⟨j - i - 1, by omega⟩ := by
    intro h0; apply hσj
    have h1 := congrArg (fun p : Perm (Fin (i + (j - i) + (n - j))) ↦
      p (middleEmb i (j - i) (n - j) ⟨j - i - 1, by omega⟩)) hσ_mid
    rw [embedMiddle_apply_middle, h0] at h1
    have h2 := congrArg (finCongr hcast_n) h1.symm
    simp only [σ', Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at h2
    have hml : finCongr hcast_n (middleEmb i (j - i) (n - j) ⟨j - i - 1, by omega⟩) =
        ⟨j - 1, by omega⟩ := Fin.ext (by simp; omega)
    rwa [hml] at h2
  have hcast_k : i + (k - i - (n - j)) + (n - j) = k := by omega
  let τ' : Perm (Fin (i + (k - i - (n - j)) + (n - j))) := (finCongr hcast_k).symm.permCongr τ
  obtain ⟨τ_mid, hτ_mid⟩ := exists_embedMiddle_of_fixes (σ := τ')
    (fun x hx ↦ by
      simp only [τ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hτL (finCongr hcast_k x) (by simpa using hx)
      rw [hfix, Equiv.symm_apply_apply])
    (fun x hx ↦ by
      simp only [τ', Equiv.permCongr_apply, Equiv.symm_symm]
      have hfix := hτR (finCongr hcast_k x) (by simp; omega)
      rw [hfix, Equiv.symm_apply_apply])
  have hres := q_general_sigma_embedMiddle (by omega : 2 ≤ j - i) hσ_mid0 hσ_midlast
    (hσ_mid ▸ hA') (by omega : 2 * (j - i) + 1 ≤ k - i - (n - j)) τ_mid
  rw [hτ_mid] at hres
  rw [satisfiesPermId_iff_eval_eq]
  intro v
  have h := (satisfiesPermId_iff_eval_eq (by omega : 0 < i + (k - i - (n - j)) + (n - j)) τ').mp
    hres (v ∘ finCongr hcast_k)
  rw [lift_permWord_finCongr (by omega : 0 < i + (k - i - (n - j)) + (n - j)) hcast_k v 1,
    lift_permWord_finCongr (by omega : 0 < i + (k - i - (n - j)) + (n - j)) hcast_k v τ'] at h
  have hone : (finCongr hcast_k).permCongr
      (1 : Perm (Fin (i + (k - i - (n - j)) + (n - j)))) = 1 := by ext x; simp
  have hτ_eq : (finCongr hcast_k).permCongr τ' = τ := by
    ext x; simp [τ', Equiv.permCongr_apply]
  rwa [hone, hτ_eq] at h

/-- Vanishing of all `k`-fold products implies `idealPow (⊤ : TwoSidedIdeal A) k = ⊥`. -/
theorem idealPow_top_eq_bot_of_lift_permWord_eq_zero {k : ℕ} (hk : 0 < k)
    (h : ∀ v : Fin k → A, lift v (permWord hk 1) = 0) :
    idealPow (⊤ : TwoSidedIdeal A) k = ⊥ := by
  have hgen : ∀ (m : ℕ) (hm : 0 < m) (x : A), x ∈ idealPow (⊤ : TwoSidedIdeal A) m →
      ∀ (r : ℕ) (u : Fin r → A), m + r = k → rightMul x (List.ofFn u) = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro x hx r u hmr
      rcases eq_or_ne m 0 with rfl | hm0
      · have hcast : 0 + 1 + r = k := by omega
        let v : Fin k → A := fun t ↦
          if ht : t.1 = 0 then x else u ⟨t.1 - 1, by omega⟩
        have hv : lift v (permWord hk 1) = rightMul x (List.ofFn u) := by
          have hsp := lift_permWord_embedMiddle (i := 0) (m := 1) (r := r) (by omega)
            (1 : Perm (Fin 1)) (v ∘ finCongr hcast)
          have hone : (finCongr hcast).permCongr (1 : Perm (Fin (0 + 1 + r))) = 1 := by ext t; simp
          rw [embedMiddle_one, lift_permWord_finCongr (by omega) hcast v 1, hone] at hsp
          rw [hsp]
          simp only [List.ofFn_zero, leftMul_nil, permWord_def, FreeSemigroup.ofFin_one,
            FreeSemigroup.lift_of, Function.comp_apply, Equiv.Perm.one_apply]
          have hv0 : v (finCongr hcast (middleEmb 0 1 r 0)) = x := by
            have h0 : middleEmb 0 1 r 0 = 0 := Fin.ext (by rw [middleEmb_apply]; rfl)
            rw [h0]; simp [v]
          have hvu : List.ofFn (fun t : Fin r ↦
              v (finCongr hcast ⟨0 + 1 + t.1, by omega⟩)) = List.ofFn u := by
            congr 1; ext t; simp [v]
          rw [hv0, hvu]
        rw [← hv]; exact h v
      · have hm' : 0 < m := Nat.pos_of_ne_zero hm0
        rw [idealPow_succ_pos (⊤ : TwoSidedIdeal A) hm'] at hx
        refine TwoSidedIdeal.mul_induction_on (p := fun y ↦ rightMul y (List.ofFn u) = 0) hx
          (fun a ha b _ ↦ ?_) (rightMul_zero _)
          (fun y₁ y₂ h₁ h₂ ↦ by rw [rightMul_add, h₁, h₂, add_zero])
          (fun y hy ↦ by rw [rightMul_neg, hy, neg_zero])
        have hstep := ih hm' a ha (r + 1) (Fin.cons b u) (by omega)
        simpa [List.ofFn_succ, rightMul_cons] using hstep
  rw [eq_bot_iff]
  intro x hx
  have h0 := hgen k hk x hx 0 Fin.elim0 (by omega)
  simpa using h0

/-- Theorem `thm:nil` (`main.tex:590-601`): over a field `K`, any associative (non-unital)
`K`-algebra `A` satisfying `x_1⋯x_n = q x_σ` (`0 < n`, any `σ : Perm (Fin n)`, `q ≠ 1`) is
nilpotent: there exists `k > 0` such that every `k`-fold product in `A` vanishes and
`idealPow (⊤ : TwoSidedIdeal A) k = ⊥`. -/
theorem nilpotent_of_satisfiesQPermId {K : Type*} [Field K]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {n : ℕ} (hn : 0 < n) {q : K} (hq : q ≠ 1) {σ : Perm (Fin n)}
    (hA : SatisfiesQPermId K A hn q σ) :
    ∃ (k : ℕ) (hk : 0 < k),
      (∀ v : Fin k → A, lift v (permWord hk 1) = 0) ∧
      idealPow (⊤ : TwoSidedIdeal A) k = ⊥ := by
  have hne : (1 : K) - q ≠ 0 := sub_ne_zero.mpr hq.symm
  by_cases hσ1 : σ = 1
  · subst hσ1
    refine ⟨n, hn, fun v ↦ ?_, ?_⟩
    · have h := (satisfiesQPermId_iff_eval_eq hn q 1).mp hA v
      have hsub : (1 - q) • lift v (permWord hn 1) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]; exact h
      have := congrArg ((1 - q)⁻¹ • ·) hsub
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    · refine idealPow_top_eq_bot_of_lift_permWord_eq_zero hn fun v ↦ ?_
      have h := (satisfiesQPermId_iff_eval_eq hn q 1).mp hA v
      have hsub : (1 - q) • lift v (permWord hn 1) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]; exact h
      have := congrArg ((1 - q)⁻¹ • ·) hsub
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
  · classical
    let S : Finset (Fin n) := Finset.univ.filter (fun x ↦ σ x ≠ x)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hσ1; apply Equiv.ext; intro x
      by_contra hx
      simp only [Equiv.Perm.one_apply] at hx
      have hmem : x ∈ S := by simp [S, hx]
      rw [h] at hmem; exact Finset.notMem_empty x hmem
    let xMin : Fin n := S.min' hS
    let xMax : Fin n := S.max' hS
    have hxMin_mem : σ xMin ≠ xMin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hxMax_mem : σ xMax ≠ xMax := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hmin_lt_max : xMin.1 < xMax.1 := by
      have hle : xMin ≤ xMax := Finset.min'_le S xMax (Finset.max'_mem S hS)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hmem_img : σ xMin ∈ S := by
          simp only [S, Finset.mem_univ, true_and, Finset.mem_filter]
          intro hfix; exact hxMin_mem (σ.injective hfix)
        have h1 : xMin ≤ σ xMin := Finset.min'_le S _ hmem_img
        have h2 : σ xMin ≤ xMax := Finset.le_max' S _ hmem_img
        rw [← heq] at h2
        exact hxMin_mem (le_antisymm h2 h1)
      · exact hlt
    let i : ℕ := xMin.1
    let j : ℕ := xMax.1 + 1
    have hij : i + 2 ≤ j := by omega
    have hjn : j ≤ n := by have := xMax.isLt; omega
    have hL : ∀ x : Fin n, x.1 < i → σ x = x := fun x hx ↦ by
      by_contra hne'
      have hmem : x ∈ S := by simp [S, hne']
      have hle : xMin ≤ x := Finset.min'_le S x hmem
      have : i ≤ x.1 := hle; omega
    have hR : ∀ x : Fin n, j ≤ x.1 → σ x = x := fun x hx ↦ by
      by_contra hne'
      have hmem : x ∈ S := by simp [S, hne']
      have hle : x ≤ xMax := Finset.le_max' S x hmem
      have : x.1 ≤ xMax.1 := hle; omega
    have hσi : σ ⟨i, by omega⟩ ≠ ⟨i, by omega⟩ := by
      have : (⟨i, by omega⟩ : Fin n) = xMin := Fin.ext rfl
      rw [this]; exact hxMin_mem
    have hσj : σ ⟨j - 1, by omega⟩ ≠ ⟨j - 1, by omega⟩ := by
      have : (⟨j - 1, by omega⟩ : Fin n) = xMax := Fin.ext (by simp [j])
      rw [this]; exact hxMax_mem
    let k : ℕ := i + (2 * (j - i) + 1) + (n - j)
    have hk : 0 < k := by omega
    have hnk : n ≤ k := by omega
    let σ' : Perm (Fin k) := viaEmbedding σ (Fin.castLEEmb hnk)
    have hσ'L : ∀ x : Fin k, x.1 < i → σ' x = x := fun x hx ↦ by
      have hx' : x = Fin.castLEEmb hnk ⟨x.1, by omega⟩ := Fin.ext rfl
      rw [hx', viaEmbedding_apply, hL ⟨x.1, by omega⟩ hx]
    have hσ'R : ∀ x : Fin k, k - (n - j) ≤ x.1 → σ' x = x := fun x hx ↦ by
      by_cases hxn : x.1 < n
      · have hx' : x = Fin.castLEEmb hnk ⟨x.1, hxn⟩ := Fin.ext rfl
        have hjx : j ≤ x.1 := by simp only [k] at hx; omega
        rw [hx', viaEmbedding_apply, hR ⟨x.1, hxn⟩ hjx]
      · refine viaEmbedding_apply_of_notMem _ _ _ ?_
        rintro ⟨y, rfl⟩; exact hxn y.isLt
    have h_eq1 : SatisfiesPermId K A hk σ' :=
      q_general_sigma hij hjn hL hR hσi hσj hA le_rfl hσ'L hσ'R
    have h_eqq : SatisfiesQPermId K A hk q σ' := by
      have hcast : 0 + n + (k - n) = k := by omega
      have hA_emb : SatisfiesQPermId K A (by omega : 0 < 0 + n + (k - n)) q
          (embedMiddle 0 (k - n) σ) := by
        rw [satisfiesQPermId_iff_eval_eq]
        intro v
        have h1 := lift_permWord_embedMiddle (i := 0) (m := n) (r := k - n) hn 1 v
        rw [embedMiddle_one] at h1
        have h2 := lift_permWord_embedMiddle (i := 0) (m := n) (r := k - n) hn σ v
        rw [h1, h2, List.ofFn_zero, leftMul_nil, leftMul_nil,
          (satisfiesQPermId_iff_eval_eq hn q σ).mp hA (fun t ↦ v (middleEmb 0 n (k - n) t)),
          rightMul_smul]
      have heq_perm : (finCongr hcast).permCongr (embedMiddle 0 (k - n) σ) = σ' := by
        ext x
        simp only [Equiv.permCongr_apply, finCongr_symm, σ']
        by_cases hxn : x.1 < n
        · have hx1 : (finCongr hcast.symm) x = middleEmb 0 n (k - n) ⟨x.1, hxn⟩ :=
            Fin.ext (by simp)
          have hx2 : x = Fin.castLEEmb hnk ⟨x.1, hxn⟩ := Fin.ext rfl
          conv_rhs => rw [hx2]
          rw [hx1, embedMiddle_apply_middle, viaEmbedding_apply]; simp
        · rw [embedMiddle_apply_ge _ (by simp; omega),
            viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨y, rfl⟩; exact hxn y.isLt)]
          simp
      rw [satisfiesQPermId_iff_eval_eq]
      intro v
      have h := (satisfiesQPermId_iff_eval_eq (by omega : 0 < 0 + n + (k - n)) q
        (embedMiddle 0 (k - n) σ)).mp hA_emb (v ∘ finCongr hcast)
      have hone : (finCongr hcast).permCongr (1 : Perm (Fin (0 + n + (k - n)))) = 1 := by
        ext t; simp
      rw [lift_permWord_finCongr (by omega) hcast v 1,
        lift_permWord_finCongr (by omega) hcast v _, hone, heq_perm] at h
      exact h
    have hvan : ∀ v : Fin k → A, lift v (permWord hk 1) = 0 := fun v ↦ by
      have h1 := (satisfiesPermId_iff_eval_eq hk σ').mp h_eq1 v
      have hq' := (satisfiesQPermId_iff_eval_eq hk q σ').mp h_eqq v
      rw [← h1] at hq'
      have hsub : (1 - q) • lift v (permWord hk 1) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]; exact hq'
      have := congrArg ((1 - q)⁻¹ • ·) hsub
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    exact ⟨k, hk, hvan, idealPow_top_eq_bot_of_lift_permWord_eq_zero hk hvan⟩

end QNeOne

end Papers.arxiv_2407_09666
