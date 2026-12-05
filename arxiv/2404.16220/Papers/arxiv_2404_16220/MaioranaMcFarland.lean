module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16220.Preliminaries

/-!
# Extended-Affine Equivalence, Maiorana–McFarland Class, and Concatenations

This module defines extended-affine (EA) equivalence, the Maiorana–McFarland class $\mathcal{M}$
and completed Maiorana–McFarland class $\mathcal{M}^\#$, and two- and four-function Boolean
concatenations, proving invariance of bentness under EA-equivalence and bentness of $\mathcal{M}^\#$
functions.

## Main declarations

- `IsEAEquiv`, `isBent_of_isEAEquiv`: extended-affine equivalence preserves bentness.
- `IsMaioranaMcFarland`, `sum_neg_one_pow_dotProduct`, `isBent_of_isMaioranaMcFarland`,
  `InCompletedMM`, `InCompletedMM.isBent`: Maiorana–McFarland and $\mathcal{M}^\#$ bent functions.
- `concat2`, `concat4`, `concat4_eq_concat2_concat2`: two-function and four-function Boolean
  concatenations.

## Source correspondence

Section 1 of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_16220

open Finset
open scoped Matrix

private lemma neg_one_pow_zmod2_zero : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide

private lemma neg_one_pow_zmod2_one : (-1 : ℤ) ^ (1 : ZMod 2).val = -1 := by decide

/-! ### Extended-Affine Equivalence and Completed Maiorana–McFarland Class $\mathcal{M}^\#$ -/

section ExtendedAffineAndMM

variable {n : ℕ}

/-- Two Boolean functions $f, f' : \mathbb{F}_2^n \to \mathbb{F}_2$ are *extended-affine (EA)
equivalent* if there exist an affine permutation $A$ of $\mathbb{F}_2^n$ and an affine function
$l : \mathbb{F}_2^n \to \mathbb{F}_2$ such that $f(A(x)) + l(x) = f'(x)$ for all $x$. -/
def IsEAEquiv (f f' : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (A : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2),
    ∀ x : Fin n → ZMod 2, f (A x) + l x = f' x

/-- Definitional unfolding of `IsEAEquiv`. -/
lemma isEAEquiv_def (f f' : (Fin n → ZMod 2) → ZMod 2) :
    IsEAEquiv f f' =
      ∃ (A : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
        (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2),
        ∀ x : Fin n → ZMod 2, f (A x) + l x = f' x :=
  rfl

lemma isEAEquiv_refl (f : (Fin n → ZMod 2) → ZMod 2) : IsEAEquiv f f :=
  ⟨AffineEquiv.refl (ZMod 2) _, AffineMap.const (ZMod 2) _ 0, fun x ↦ by simp⟩

lemma isEAEquiv_symm {f f' : (Fin n → ZMod 2) → ZMod 2} (h : IsEAEquiv f f') :
    IsEAEquiv f' f := by
  rcases h with ⟨A, l, hfl⟩
  let l' : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ -l (A.symm x)
      linear := -l.linear.comp A.symm.linear.toLinearMap
      map_vadd' := fun p v ↦ by
        have h1 : A.symm (v +ᵥ p) = A.symm.linear v +ᵥ A.symm p := A.symm.map_vadd p v
        have h2 : l (A.symm.linear v +ᵥ A.symm p) =
            l.linear (A.symm.linear v) +ᵥ l (A.symm p) := l.map_vadd (A.symm p) (A.symm.linear v)
        simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe] at h1 h2 ⊢
        rw [h1, h2]
        ring }
  refine ⟨A.symm, l', fun x ↦ ?_⟩
  have hx := hfl (A.symm x)
  simp only [AffineEquiv.apply_symm_apply] at hx
  change f' (A.symm x) + -l (A.symm x) = f x
  linear_combination -hx

lemma isEAEquiv_trans {f₁ f₂ f₃ : (Fin n → ZMod 2) → ZMod 2}
    (h₁₂ : IsEAEquiv f₁ f₂) (h₂₃ : IsEAEquiv f₂ f₃) :
    IsEAEquiv f₁ f₃ := by
  rcases h₁₂ with ⟨A₁, l₁, h₁⟩
  rcases h₂₃ with ⟨A₂, l₂, h₂⟩
  let l' : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2 :=
    { toFun := fun x ↦ l₁ (A₂ x) + l₂ x
      linear := l₁.linear.comp A₂.linear.toLinearMap + l₂.linear
      map_vadd' := fun p v ↦ by
        have hA : A₂ (v +ᵥ p) = A₂.linear v +ᵥ A₂ p := A₂.map_vadd p v
        have hl1 : l₁ (A₂.linear v +ᵥ A₂ p) = l₁.linear (A₂.linear v) +ᵥ l₁ (A₂ p) :=
          l₁.map_vadd (A₂ p) (A₂.linear v)
        have hl2 : l₂ (v +ᵥ p) = l₂.linear v +ᵥ l₂ p := l₂.map_vadd p v
        simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe] at hA hl1 hl2 ⊢
        rw [hA, hl1, hl2]
        ring }
  refine ⟨A₂.trans A₁, l', fun x ↦ ?_⟩
  change f₁ (A₁ (A₂ x)) + (l₁ (A₂ x) + l₂ x) = f₃ x
  rw [← h₂ x, ← h₁ (A₂ x)]
  ring

/-- Every affine map $l : \mathbb{F}_2^n \to \mathbb{F}_2$ has the form
$x \mapsto u \cdot x + c$. -/
lemma affineMap_eq_dotProduct_add (l : (Fin n → ZMod 2) →ᵃ[ZMod 2] ZMod 2) :
    ∃ (u : Fin n → ZMod 2) (c : ZMod 2), ∀ x : Fin n → ZMod 2, l x = dotProduct u x + c := by
  let u : Fin n → ZMod 2 := fun i ↦ l.linear (Pi.single i 1)
  refine ⟨u, l 0, fun x ↦ ?_⟩
  have hx : l (x +ᵥ (0 : Fin n → ZMod 2)) = l.linear x +ᵥ l 0 := l.map_vadd 0 x
  rw [vadd_eq_add, add_zero, vadd_eq_add] at hx
  rw [hx]
  congr 1
  have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx_eq, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, u]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every linear map $L : \mathbb{F}_2^n \to \mathbb{F}_2^n$ has an adjoint $L^T$ with respect to
`dotProduct`. -/
lemma linearMap_dotProduct_adjoint (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ L_adj : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2),
      ∀ x y : Fin n → ZMod 2, dotProduct y (L x) = dotProduct (L_adj y) x := by
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j ↦ L (Pi.single j 1) i
  refine ⟨Matrix.mulVecLin Mᵀ, fun x y ↦ ?_⟩
  have hLx : L x = Matrix.mulVecLin M x := by
    have hx_eq : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod 2) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx_eq, map_sum]
    ext i
    simp [Matrix.mulVec, dotProduct, M, Finset.sum_apply, mul_comm]
  rw [hLx]
  change dotProduct y (Matrix.mulVec M x) = dotProduct (Matrix.mulVec Mᵀ y) x
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Extended-affine equivalence preserves `IsBent`. -/
theorem isBent_of_isEAEquiv {f f' : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hea : IsEAEquiv f f') :
    IsBent f' := by
  rcases hea with ⟨A, l, hfl⟩
  rcases affineMap_eq_dotProduct_add l with ⟨u, c, hl⟩
  rcases linearMap_dotProduct_adjoint A.symm.linear.toLinearMap with ⟨A_inv_adj, hadj⟩
  refine ⟨hf.1, fun ω ↦ ?_⟩
  have hA_eq : ∀ x : Fin n → ZMod 2, A x = A.linear x + A 0 := by
    intro x
    have hx := A.map_vadd 0 x
    rwa [vadd_eq_add, add_zero, vadd_eq_add] at hx
  let ω' : Fin n → ZMod 2 := A_inv_adj (ω + u)
  have hsum : walshTransform f' ω =
      (-1 : ℤ) ^ (c + dotProduct ω' (A 0)).val * walshTransform f ω' := by
    have hchange : walshTransform f ω' =
        ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f (A x) + dotProduct ω' (A x)).val :=
      (Fintype.sum_equiv A.toEquiv
        (fun x ↦ (-1 : ℤ) ^ (f (A x) + dotProduct ω' (A x)).val)
        (fun y ↦ (-1 : ℤ) ^ (f y + dotProduct ω' y).val) fun _ ↦ rfl).symm
    rw [walshTransform_def, hchange, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfx : f' x = f (A x) + dotProduct u x + c := by
      rw [← hfl x, hl x, add_assoc]
    have hexp : f' x + dotProduct ω x =
        (c + dotProduct ω' (A 0)) + (f (A x) + dotProduct ω' (A x)) := by
      have hadj_x : dotProduct (ω + u) x = dotProduct ω' (A.linear x) := by
        simpa [ω'] using hadj (A.linear x) (ω + u)
      have hdot_ax : dotProduct ω' (A x) = dotProduct (ω + u) x + dotProduct ω' (A 0) := by
        rw [hA_eq x, dotProduct_add, hadj_x]
      have hplus : dotProduct u x + dotProduct ω x = dotProduct (ω + u) x := by
        rw [add_dotProduct]
        ring
      rw [hfx, hdot_ax, ← hplus]
      generalize f (A x) = a
      generalize dotProduct ω' (A 0) = b
      generalize dotProduct u x = d
      generalize dotProduct ω x = e
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> rfl
    rw [hexp, neg_one_pow_add_zmod2]
  rw [hsum, abs_mul, hf.2 ω']
  have hone : |(-1 : ℤ) ^ (c + dotProduct ω' (A 0)).val| = 1 := by
    rcases zmod2_eq_zero_or_one (c + dotProduct ω' (A 0)) with hz | hz <;> rw [hz]
    · rw [neg_one_pow_zmod2_zero]
      rfl
    · rw [neg_one_pow_zmod2_one]
      rfl
  rw [hone, one_mul]

/-- A Boolean function $f_0 : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ belongs to the basic
Maiorana–McFarland class $\mathcal{M}$ if $f_0(x, y) = x \cdot \pi(y) + g(y)$ for some
permutation $\pi$ of $\mathbb{F}_2^m$ and some Boolean function $g : \mathbb{F}_2^m \to
\mathbb{F}_2$. -/
def IsMaioranaMcFarland {m : ℕ} (f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2) : Prop :=
  ∃ (π : Equiv.Perm (Fin m → ZMod 2)) (g : (Fin m → ZMod 2) → ZMod 2),
    ∀ x y : Fin m → ZMod 2,
      f₀ (fun i ↦ Fin.addCases x y (i.cast (by ring : 2 * m = m + m))) =
        dotProduct x (π y) + g y

/-- Definitional unfolding of `IsMaioranaMcFarland`. -/
lemma isMaioranaMcFarland_def {m : ℕ} (f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    IsMaioranaMcFarland f₀ =
      ∃ (π : Equiv.Perm (Fin m → ZMod 2)) (g : (Fin m → ZMod 2) → ZMod 2),
        ∀ x y : Fin m → ZMod 2,
          f₀ (fun i ↦ Fin.addCases x y (i.cast (by ring : 2 * m = m + m))) =
            dotProduct x (π y) + g y :=
  rfl

/-- Character orthogonality on $\mathbb{F}_2^m$:
$\sum_{x \in \mathbb{F}_2^m} (-1)^{x \cdot \beta} = 2^m$ if $\beta = 0$, and $0$ otherwise. -/
theorem sum_neg_one_pow_dotProduct {m : ℕ} (β : Fin m → ZMod 2) :
    (∑ x : Fin m → ZMod 2, (-1 : ℤ) ^ (dotProduct x β).val) =
      if β = 0 then (2 : ℤ) ^ m else 0 := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hite : (if β = 0 then (2 : ℤ) ^ m else 0) = 0 := by simp [hβ]
    rw [hite]
    have hex : ∃ i : Fin m, β i = 1 := by
      by_contra hall
      push Not at hall
      apply hβ
      ext i
      rcases zmod2_eq_zero_or_one (β i) with hi | hi
      · exact hi
      · exact absurd hi (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let e : Fin m → ZMod 2 := Pi.single i₀ 1
    have heβ : dotProduct e β = 1 := by simp [e, hi₀]
    have hneg : (∑ x : Fin m → ZMod 2, (-1 : ℤ) ^ (dotProduct x β).val) =
        - ∑ x : Fin m → ZMod 2, (-1 : ℤ) ^ (dotProduct x β).val := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun x ↦ ?_
      change (-1 : ℤ) ^ (dotProduct x β).val = -((-1 : ℤ) ^ (dotProduct (x + e) β).val)
      rw [add_dotProduct, heβ, neg_one_pow_add_zmod2, neg_one_pow_zmod2_one]
      ring
    omega

/-- Every Maiorana–McFarland function $f_0(x, y) = x \cdot \pi(y) + g(y)$ is bent. -/
theorem isBent_of_isMaioranaMcFarland {m : ℕ} {f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₀ : IsMaioranaMcFarland f₀) :
    IsBent f₀ := by
  rcases hf₀ with ⟨π, g, hf₀⟩
  refine ⟨⟨m, by ring⟩, fun ω ↦ ?_⟩
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv, walshTransform_def]
  have hm_eq : 2 * m = m + m := by ring
  let e : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ (Fin (2 * m) → ZMod 2) :=
    { toFun := fun p i ↦ Fin.addCases p.1 p.2 (i.cast hm_eq)
      invFun := fun w ↦
        (fun i ↦ w ((Fin.castAdd m i).cast hm_eq.symm),
         fun j ↦ w ((Fin.natAdd m j).cast hm_eq.symm))
      left_inv := fun p ↦ by
        rcases p with ⟨x, y⟩
        ext i
        · have h1 : ((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq = Fin.castAdd m i := by
            ext; simp
          dsimp only
          rw [h1, Fin.addCases_left]
        · have h1 : ((Fin.natAdd m i).cast hm_eq.symm).cast hm_eq = Fin.natAdd m i := by
            ext; simp
          dsimp only
          rw [h1, Fin.addCases_right]
      right_inv := fun w ↦ by
        ext k
        obtain ⟨k', rfl⟩ : ∃ k' : Fin (m + m), k'.cast hm_eq.symm = k :=
          ⟨k.cast hm_eq, by ext; simp⟩
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k'
        · have h1 : ((Fin.castAdd m i).cast hm_eq.symm).cast hm_eq = Fin.castAdd m i := by
            ext; simp
          dsimp only
          rw [h1, Fin.addCases_left]
        · have h1 : ((Fin.natAdd m j).cast hm_eq.symm).cast hm_eq = Fin.natAdd m j := by
            ext; simp
          dsimp only
          rw [h1, Fin.addCases_right] }
  let α : Fin m → ZMod 2 := fun i ↦ ω ((Fin.castAdd m i).cast hm_eq.symm)
  let β : Fin m → ZMod 2 := fun j ↦ ω ((Fin.natAdd m j).cast hm_eq.symm)
  have hdot_ω : ∀ x y : Fin m → ZMod 2,
      dotProduct ω (fun i ↦ Fin.addCases x y (i.cast hm_eq)) =
        dotProduct x α + dotProduct y β := by
    intro x y
    simp only [dotProduct]
    have hsplit : (∑ i : Fin (2 * m), ω i * Fin.addCases x y (i.cast hm_eq)) =
        ∑ i : Fin (m + m), ω (i.cast hm_eq.symm) * Fin.addCases x y i := by
      refine (Fintype.sum_equiv (finCongr hm_eq.symm)
        (fun i ↦ ω (i.cast hm_eq.symm) * Fin.addCases x y i)
        (fun j ↦ ω j * Fin.addCases x y (j.cast hm_eq)) fun i ↦ ?_).symm
      have h1 : (i.cast hm_eq.symm).cast hm_eq = i := by ext; simp
      change ω (i.cast hm_eq.symm) * Fin.addCases x y i =
        ω (i.cast hm_eq.symm) * Fin.addCases x y ((i.cast hm_eq.symm).cast hm_eq)
      rw [h1]
    rw [hsplit, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.addCases_left, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.addCases_right, mul_comm]
  rw [← Equiv.sum_comp e]
  have hsum_e : (∑ p : (Fin m → ZMod 2) × (Fin m → ZMod 2),
      (-1 : ℤ) ^ (f₀ (e p) + dotProduct ω (e p)).val) =
      ∑ p : (Fin m → ZMod 2) × (Fin m → ZMod 2),
        (-1 : ℤ) ^ (dotProduct p.1 (π p.2) + g p.2 + (dotProduct p.1 α + dotProduct p.2 β)).val :=
    Finset.sum_congr rfl fun p _ ↦ by
      change (-1 : ℤ) ^ (f₀ (fun i ↦ Fin.addCases p.1 p.2 (i.cast hm_eq)) +
        dotProduct ω (fun i ↦ Fin.addCases p.1 p.2 (i.cast hm_eq))).val = _
      rw [hf₀ p.1 p.2, hdot_ω p.1 p.2]
  rw [hsum_e, Fintype.sum_prod_type, Finset.sum_comm]
  have hinner : ∀ y : Fin m → ZMod 2,
      (∑ x : Fin m → ZMod 2,
          (-1 : ℤ) ^ (dotProduct x (π y) + g y + (dotProduct x α + dotProduct y β)).val) =
        (-1 : ℤ) ^ (g y + dotProduct y β).val *
          if π y + α = 0 then (2 : ℤ) ^ m else 0 := by
    intro y
    rw [← sum_neg_one_pow_dotProduct (π y + α), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hexp : dotProduct x (π y) + g y + (dotProduct x α + dotProduct y β) =
        (g y + dotProduct y β) + dotProduct x (π y + α) := by
      rw [dotProduct_add]
      ring
    rw [hexp, neg_one_pow_add_zmod2]
  simp_rw [hinner]
  let y₀ : Fin m → ZMod 2 := π.symm α
  have hy₀ : π y₀ + α = 0 := by simp [y₀]
  have hsingle :
      (∑ y : Fin m → ZMod 2,
          (-1 : ℤ) ^ (g y + dotProduct y β).val *
            (if π y + α = 0 then (2 : ℤ) ^ m else 0)) =
        (-1 : ℤ) ^ (g y₀ + dotProduct y₀ β).val *
          (if π y₀ + α = 0 then (2 : ℤ) ^ m else 0) := by
    refine Finset.sum_eq_single y₀ (fun y _ hy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ y₀) h)
    have hne : π y + α ≠ 0 := by
      intro h0
      apply hy
      apply π.injective
      have hpi : π y = α := by
        have := congrArg (· + α) h0
        simpa [add_assoc] using this
      simpa [y₀] using hpi
    simp [hne]
  rw [hsingle, ite_eq_left hy₀, abs_mul]
  have hone : |(-1 : ℤ) ^ (g y₀ + dotProduct y₀ β).val| = 1 := by
    rcases zmod2_eq_zero_or_one (g y₀ + dotProduct y₀ β) with hz | hz <;> rw [hz]
    · rw [neg_one_pow_zmod2_zero]
      rfl
    · rw [neg_one_pow_zmod2_one]
      rfl
  rw [hone, one_mul, abs_of_pos (by positivity)]

/-- A Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ belongs to the *completed
Maiorana–McFarland class* $\mathcal{M}^\#$ if $n = 2m$ is even and $f$ is EA-equivalent to some
Maiorana–McFarland function $f_0 \in \mathcal{M}$. -/
def InCompletedMM (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (m : ℕ) (h : n = 2 * m) (f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2),
    IsMaioranaMcFarland f₀ ∧ IsEAEquiv (fun x ↦ f (fun i ↦ x (i.cast h))) f₀

/-- Definitional unfolding of `InCompletedMM`. -/
lemma inCompletedMM_def (f : (Fin n → ZMod 2) → ZMod 2) :
    InCompletedMM f =
      ∃ (m : ℕ) (h : n = 2 * m) (f₀ : (Fin (2 * m) → ZMod 2) → ZMod 2),
        IsMaioranaMcFarland f₀ ∧ IsEAEquiv (fun x ↦ f (fun i ↦ x (i.cast h))) f₀ :=
  rfl

/-- Every function in $\mathcal{M}^\#$ is bent. -/
theorem InCompletedMM.isBent {f : (Fin n → ZMod 2) → ZMod 2} (hf : InCompletedMM f) :
    IsBent f := by
  rcases hf with ⟨m, rfl, f₀, hf₀, hea⟩
  have hf₀_bent := isBent_of_isMaioranaMcFarland hf₀
  have hf'_bent := isBent_of_isEAEquiv hf₀_bent (isEAEquiv_symm hea)
  simpa using hf'_bent

end ExtendedAffineAndMM

/-! ### Concatenations of Two and Four Boolean Functions -/

section Concatenations

variable {n : ℕ}

@[scoped simp]
lemma snoc_add_snoc (z₁ z₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) :
    (Fin.snoc z₁ b₁ + Fin.snoc z₂ b₂ : Fin (n + 1) → ZMod 2) =
      Fin.snoc (z₁ + z₂) (b₁ + b₂) := by
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp

/-- Concatenation $f_1 \Vert f_2 : \mathbb{F}_2^{n+1} \to \mathbb{F}_2$ of two Boolean functions
$f_1, f_2 : \mathbb{F}_2^n \to \mathbb{F}_2$, defined by
$(f_1 \Vert f_2)(z, z_{n+1}) = f_1(z) + z_{n+1}(f_1(z) + f_2(z))$. -/
def concat2 (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) (w : Fin (n + 1) → ZMod 2) : ZMod 2 :=
  f₁ (Fin.init w) + w (Fin.last n) * (f₁ (Fin.init w) + f₂ (Fin.init w))

/-- Definitional unfolding of `concat2`. -/
lemma concat2_def (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) (w : Fin (n + 1) → ZMod 2) :
    concat2 f₁ f₂ w =
      f₁ (Fin.init w) + w (Fin.last n) * (f₁ (Fin.init w) + f₂ (Fin.init w)) :=
  rfl

@[grind =]
lemma concat2_snoc (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (b : ZMod 2) :
    concat2 f₁ f₂ (Fin.snoc z b) = f₁ z + b * (f₁ z + f₂ z) := by
  simp [concat2_def]

@[simp]
lemma concat2_snoc_zero (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    concat2 f₁ f₂ (Fin.snoc z 0) = f₁ z := by
  simp [concat2_snoc]

@[simp]
lemma concat2_snoc_one (f₁ f₂ : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    concat2 f₁ f₂ (Fin.snoc z 1) = f₂ z := by
  simp only [concat2_snoc, one_mul]
  rw [← add_assoc, zmod2_add_self, zero_add]

/-- Concatenation $f_1 \Vert f_2 \Vert f_3 \Vert f_4 : \mathbb{F}_2^{n+2} \to \mathbb{F}_2$ of
four Boolean functions $f_1, f_2, f_3, f_4 : \mathbb{F}_2^n \to \mathbb{F}_2$, defined by
$f(z, z_{n+1}, z_{n+2}) = f_1(z) + z_{n+1} z_{n+2} (f_1 + f_2 + f_3 + f_4)(z) +
z_{n+1} (f_1 + f_2)(z) + z_{n+2} (f_1 + f_3)(z)$. -/
def concat4 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) : ZMod 2 :=
  let z := Fin.init (Fin.init w)
  let b₁ := w (Fin.castSucc (Fin.last n))
  let b₂ := w (Fin.last (n + 1))
  f₁ z + b₁ * b₂ * (f₁ z + f₂ z + f₃ z + f₄ z) +
    b₁ * (f₁ z + f₂ z) + b₂ * (f₁ z + f₃ z)

/-- Definitional unfolding of `concat4`. -/
lemma concat4_def (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ w =
      let z := Fin.init (Fin.init w)
      let b₁ := w (Fin.castSucc (Fin.last n))
      let b₂ := w (Fin.last (n + 1))
      f₁ z + b₁ * b₂ * (f₁ z + f₂ z + f₃ z + f₄ z) +
        b₁ * (f₁ z + f₂ z) + b₂ * (f₁ z + f₃ z) :=
  rfl

@[grind =]
lemma concat4_snoc_snoc (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z b₁) b₂) =
      f₁ z + b₁ * b₂ * (f₁ z + f₂ z + f₃ z + f₄ z) +
        b₁ * (f₁ z + f₂ z) + b₂ * (f₁ z + f₃ z) := by
  simp [concat4_def, Fin.snoc_castSucc]

@[simp]
lemma concat4_snoc_zero_zero (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 0) 0) = f₁ z := by
  simp [concat4_snoc_snoc]

@[simp]
lemma concat4_snoc_one_zero (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 1) 0) = f₂ z := by
  simp only [concat4_snoc_snoc, one_mul, mul_zero, zero_mul, add_zero]
  rw [← add_assoc, zmod2_add_self, zero_add]

@[simp]
lemma concat4_snoc_zero_one (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 0) 1) = f₃ z := by
  simp only [concat4_snoc_snoc, zero_mul, add_zero, one_mul]
  rw [← add_assoc, zmod2_add_self, zero_add]

@[simp]
lemma concat4_snoc_one_one (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin n → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 1) 1) = f₄ z := by
  simp only [concat4_snoc_snoc, one_mul]
  generalize f₁ z = a
  generalize f₂ z = b
  generalize f₃ z = c
  generalize f₄ z = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- Decomposition of a four-function concatenation as nested two-function concatenations. -/
lemma concat4_eq_concat2_concat2 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    concat4 f₁ f₂ f₃ f₄ = concat2 (concat2 f₁ f₂) (concat2 f₃ f₄) := by
  ext w
  obtain ⟨w', b₂, rfl⟩ : ∃ w' b₂, Fin.snoc w' b₂ = w :=
    ⟨Fin.init w, w (Fin.last (n + 1)), Fin.snoc_init_self w⟩
  obtain ⟨z, b₁, rfl⟩ : ∃ z b₁, Fin.snoc z b₁ = w' :=
    ⟨Fin.init w', w' (Fin.last n), Fin.snoc_init_self w'⟩
  simp only [concat4_snoc_snoc, concat2_snoc]
  generalize f₁ z = a
  generalize f₂ z = b
  generalize f₃ z = c
  generalize f₄ z = d
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases a <;> fin_cases b <;>
    fin_cases c <;> fin_cases d <;> rfl

end Concatenations

end Papers.arxiv_2404_16220
