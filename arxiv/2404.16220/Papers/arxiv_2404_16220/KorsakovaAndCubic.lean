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

public import Papers.arxiv_2404_16220.DesignGH

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Korsakova Constructions and Cubic Bent Functions Outside $\mathcal{M}^\#$

This module formalizes Korsakova's two secondary bent constructions $f$ and $f'$ in $n + 2$
variables, proves their bentness and exact $\mathcal{M}^\#$-membership equivalence with $g$,
constructs an explicit $10$-variable cubic bent function outside $\mathcal{M}^\#$ under standard
Lean axioms, establishes the existence of cubic bent functions outside $\mathcal{M}^\#$ for all
even $n \ge 10$, and instantiates the explicit design $g \Vert h \Vert g \Vert (h + 1)$ on the
$10$-variable cubic bent function.

## Main declarations

- `korsakovaF`, `korsakovaF'`: Korsakova's secondary bent constructions on $\mathbb{F}_2^{n+2}$.
- `isEAEquiv_korsakovaF_korsakovaF'`: extended-affine equivalence between `korsakovaF` and
  `korsakovaF'`.
- `isBent_korsakova`, `isBent_korsakova'`: bentness of both Korsakova constructions.
- `inCompletedMM_iff_of_isEAEquiv`: invariance of $\mathcal{M}^\#$-membership under
  EA-equivalence.
- `inCompletedMM_korsakova_iff`, `inCompletedMM_korsakova'_iff`: characterization
  $f \in \mathcal{M}^\# \iff g \in \mathcal{M}^\#$ and $f' \in \mathcal{M}^\# \iff g \in
  \mathcal{M}^\#$.
- `walshTransform_directSum`, `isBent_directSum`, `bentDual_directSum`: Walsh–Hadamard transform,
  bentness, and dual of direct sums $g_1(x) + g_2(y)$.
- `cubicBent10`, `isBent_cubicBent10`, `algDeg_cubicBent10`, `not_inCompletedMM_cubicBent10`:
  explicit $10$-variable cubic bent function outside $\mathcal{M}^\#$.
- `exists_cubic_isBent_outside_MM`: existence of cubic bent functions outside $\mathcal{M}^\#$ for
  every even $n \ge 10$.
- `designGH_cubicBent10_witness`: non-vacuity witness for
  `not_inCompletedMM_concat4_ghg_succ_of_not_inCompletedMM` at $n = 10$.

## Source correspondence

Section 4.2 (`\label{th: Korsakova}`, and
the cubic bent corollary for $n \ge 10$) of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`),
together with a self-contained proof of the $10$-variable cubic bent base case from Polujan–Pott
(2020) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_16220

open Finset
open scoped Matrix

/-! ### Korsakova Secondary Constructions and $\mathcal{M}^\#$-Invariance -/

section KorsakovaConstruction

variable {n : ℕ}

private lemma eq_snoc_snoc (w : Fin (n + 2) → ZMod 2) :
    ∃ (z : Fin n → ZMod 2) (b₁ b₂ : ZMod 2), Fin.snoc (Fin.snoc z b₁) b₂ = w := by
  refine ⟨Fin.init (Fin.init w), (Fin.init w) (Fin.last n), w (Fin.last (n + 1)), ?_⟩
  rw [Fin.snoc_init_self, Fin.snoc_init_self]

/-- Korsakova's first secondary bent construction on $\mathbb{F}_2^{n+2}$:
$f(z, z_{n+1}, z_{n+2}) = g(z) + z_{n+1} (\alpha \cdot z) + z_{n+1} z_{n+2}$. -/
def korsakovaF (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) : ZMod 2 :=
  g (Fin.init (Fin.init w)) +
    w (Fin.castSucc (Fin.last n)) * dotProduct α (Fin.init (Fin.init w)) +
    w (Fin.castSucc (Fin.last n)) * w (Fin.last (n + 1))

/-- Definitional unfolding of `korsakovaF`. -/
lemma korsakovaF_def (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) :
    korsakovaF g α w =
      g (Fin.init (Fin.init w)) +
        w (Fin.castSucc (Fin.last n)) * dotProduct α (Fin.init (Fin.init w)) +
        w (Fin.castSucc (Fin.last n)) * w (Fin.last (n + 1)) := by
  unfold korsakovaF; rfl

/-- Evaluation of `korsakovaF` at $(z, b_1, b_2)$. -/
@[simp, grind =]
lemma korsakovaF_snoc_snoc (g : (Fin n → ZMod 2) → ZMod 2) (α z : Fin n → ZMod 2)
    (b₁ b₂ : ZMod 2) :
    korsakovaF g α (Fin.snoc (Fin.snoc z b₁) b₂) =
      g z + b₁ * dotProduct α z + b₁ * b₂ := by
  simp [korsakovaF_def, Fin.snoc_castSucc]

/-- `korsakovaF g α` coincides with the four-function concatenation
$g \Vert (g + \alpha \cdot \mathrm{id}) \Vert g \Vert (g + \alpha \cdot \mathrm{id} + 1)$. -/
lemma korsakovaF_eq_concat4 (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    korsakovaF g α =
      concat4 g (fun z ↦ g z + dotProduct α z) g (fun z ↦ g z + dotProduct α z + 1) := by
  ext w
  obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
  rw [korsakovaF_snoc_snoc, concat4_snoc_snoc]
  generalize g z = a
  generalize dotProduct α z = d
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases a <;> fin_cases d <;> rfl

/-- Korsakova's second secondary bent construction on $\mathbb{F}_2^{n+2}$:
$f'(z, z_{n+1}, z_{n+2}) = g(z) + (z_{n+1} + z_{n+2}) (\alpha \cdot z) + z_{n+1} z_{n+2}$. -/
def korsakovaF' (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) : ZMod 2 :=
  g (Fin.init (Fin.init w)) +
    (w (Fin.castSucc (Fin.last n)) + w (Fin.last (n + 1))) *
      dotProduct α (Fin.init (Fin.init w)) +
    w (Fin.castSucc (Fin.last n)) * w (Fin.last (n + 1))

/-- Definitional unfolding of `korsakovaF'`. -/
lemma korsakovaF'_def (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2)
    (w : Fin (n + 2) → ZMod 2) :
    korsakovaF' g α w =
      g (Fin.init (Fin.init w)) +
        (w (Fin.castSucc (Fin.last n)) + w (Fin.last (n + 1))) *
          dotProduct α (Fin.init (Fin.init w)) +
        w (Fin.castSucc (Fin.last n)) * w (Fin.last (n + 1)) := by
  unfold korsakovaF'; rfl

/-- Evaluation of `korsakovaF'` at $(z, b_1, b_2)$. -/
@[simp, grind =]
lemma korsakovaF'_snoc_snoc (g : (Fin n → ZMod 2) → ZMod 2) (α z : Fin n → ZMod 2)
    (b₁ b₂ : ZMod 2) :
    korsakovaF' g α (Fin.snoc (Fin.snoc z b₁) b₂) =
      g z + (b₁ + b₂) * dotProduct α z + b₁ * b₂ := by
  simp [korsakovaF'_def, Fin.snoc_castSucc]

private def korsakovaInvol (n : ℕ) :
    (Fin (n + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) where
  toFun w := Fin.snoc (Fin.snoc (Fin.init (Fin.init w))
    (w (Fin.castSucc (Fin.last n)) + w (Fin.last (n + 1)))) (w (Fin.last (n + 1)))
  map_add' u v := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · simp [Fin.init]
      · simp [Fin.snoc_castSucc]
        ring
    · simp
  map_smul' c u := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
      · simp [Fin.init]
      · simp [Fin.snoc_castSucc, mul_add]
    · simp
  invFun w := Fin.snoc (Fin.snoc (Fin.init (Fin.init w))
    (w (Fin.castSucc (Fin.last n)) + w (Fin.last (n + 1)))) (w (Fin.last (n + 1)))
  left_inv w := by
    obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
    simp [Fin.snoc_castSucc, add_assoc, zmod2_add_self]
  right_inv w := by
    obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
    simp [Fin.snoc_castSucc, add_assoc, zmod2_add_self]

/-- The two Korsakova constructions `korsakovaF g α` and `korsakovaF' g α` are extended-affine
equivalent via $(z, b_1, b_2) \mapsto (z, b_1 + b_2, b_2)$ together with the linear term $b_2$. -/
lemma isEAEquiv_korsakovaF_korsakovaF' (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    IsEAEquiv (korsakovaF g α) (korsakovaF' g α) := by
  let lLin : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun w ↦ w (Fin.last (n + 1))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨(korsakovaInvol n).toAffineEquiv, lLin.toAffineMap, fun w ↦ ?_⟩
  obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
  have hinv : korsakovaInvol n (Fin.snoc (Fin.snoc z b₁) b₂) =
      Fin.snoc (Fin.snoc z (b₁ + b₂)) b₂ := by
    simp [korsakovaInvol, Fin.snoc_castSucc]
  have hl : lLin.toAffineMap (Fin.snoc (Fin.snoc z b₁) b₂) = b₂ := by
    simp [lLin]
  change korsakovaF g α (korsakovaInvol n (Fin.snoc (Fin.snoc z b₁) b₂)) +
      lLin.toAffineMap (Fin.snoc (Fin.snoc z b₁) b₂) =
    korsakovaF' g α (Fin.snoc (Fin.snoc z b₁) b₂)
  rw [hinv, hl, korsakovaF_snoc_snoc, korsakovaF'_snoc_snoc]
  generalize g z = a
  generalize dotProduct α z = d
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases d <;> rfl

private def dotLinearMap (α : Fin n → ZMod 2) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun z := dotProduct α z
  map_add' u v := dotProduct_add α u v
  map_smul' c u := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isBent_add_dotProduct {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g)
    (α : Fin n → ZMod 2) :
    IsBent (fun z ↦ g z + dotProduct α z) :=
  isBent_of_isEAEquiv hg
    ⟨AffineEquiv.refl (ZMod 2) _, (dotLinearMap α).toAffineMap, fun _ ↦ rfl⟩

/-- If $g : \mathbb{F}_2^n \to \mathbb{F}_2$ is bent, then `korsakovaF g α` is bent for every
$\alpha \in \mathbb{F}_2^n$. -/
theorem isBent_korsakova {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g)
    (α : Fin n → ZMod 2) :
    IsBent (korsakovaF g α) := by
  rw [korsakovaF_eq_concat4]
  exact isBent_concat4_ghg_succ hg (isBent_add_dotProduct hg α)

/-- If $g : \mathbb{F}_2^n \to \mathbb{F}_2$ is bent, then `korsakovaF' g α` is bent for every
$\alpha \in \mathbb{F}_2^n$. -/
theorem isBent_korsakova' {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g)
    (α : Fin n → ZMod 2) :
    IsBent (korsakovaF' g α) :=
  isBent_of_isEAEquiv (isBent_korsakova hg α) (isEAEquiv_korsakovaF_korsakovaF' g α)

private lemma inCompletedMM_of_isEAEquiv {f f' : (Fin n → ZMod 2) → ZMod 2}
    (hea : IsEAEquiv f f') (hf : InCompletedMM f) :
    InCompletedMM f' := by
  rcases hea with ⟨A, l, hfl⟩
  have hf_bent : IsBent f := hf.isBent
  have hf'_bent : IsBent f' := isBent_of_isEAEquiv hf_bent ⟨A, l, hfl⟩
  obtain ⟨V, hVf, hVdim⟩ := (inCompletedMM_iff_exists_isMSubspace hf_bent).mp hf
  let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := V.map A.symm.linear.toLinearMap
  have hV'map : V'.map A.linear.toLinearMap = V := by
    ext y
    simp only [V', Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨A.symm.linear y, ⟨y, hy, rfl⟩, by simp⟩
  have hV'f' : IsMSubspace f' V' :=
    (isMSubspace_of_isEAEquiv A l hfl V').mpr (hV'map ▸ hVf)
  have hV'dim : Module.finrank (ZMod 2) V' = n / 2 := by
    rw [LinearEquiv.finrank_map_eq A.symm.linear V, hVdim]
  exact (inCompletedMM_iff_isBent_and_exists_isMSubspace f').mpr ⟨hf'_bent, V', hV'f', hV'dim⟩

/-- Membership in the completed Maiorana–McFarland class $\mathcal{M}^\#$ is invariant under
extended-affine equivalence. -/
theorem inCompletedMM_iff_of_isEAEquiv {f f' : (Fin n → ZMod 2) → ZMod 2}
    (hea : IsEAEquiv f f') :
    InCompletedMM f ↔ InCompletedMM f' :=
  ⟨inCompletedMM_of_isEAEquiv hea, inCompletedMM_of_isEAEquiv (isEAEquiv_symm hea)⟩

private lemma isBent_of_isBent_korsakova {g : (Fin n → ZMod 2) → ZMod 2}
    {α : Fin n → ZMod 2} (hf : IsBent (korsakovaF g α)) :
    IsBent g := by
  have heven : Even n := by
    rcases hf.1 with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  refine ⟨heven, fun ω ↦ ?_⟩
  let h : (Fin n → ZMod 2) → ZMod 2 := fun z ↦ g z + dotProduct α z
  have hwalsh : walshTransform (korsakovaF g α) (Fin.snoc (Fin.snoc ω 0) 0) =
      2 * walshTransform g ω := by
    rw [korsakovaF_eq_concat4, walshTransform_concat4]
    change walshTransform g ω + (-1 : ℤ) ^ (0 : ZMod 2).val * walshTransform h ω +
      (-1 : ℤ) ^ (0 : ZMod 2).val * walshTransform g ω +
      (-1 : ℤ) ^ ((0 : ZMod 2) + 0).val * walshTransform (fun z ↦ h z + 1) ω =
      2 * walshTransform g ω
    rw [walshTransform_add_one]
    have hz : (-1 : ℤ) ^ (0 : ZMod 2).val = 1 := by decide
    have hzz : ((0 : ZMod 2) + 0) = 0 := by decide
    rw [hzz, hz]
    ring
  have habs := hf.2 (Fin.snoc (Fin.snoc ω 0) 0)
  rw [hwalsh, abs_mul, show |(2 : ℤ)| = 2 from by decide] at habs
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  rw [hdiv, pow_succ'] at habs
  omega

/-- `korsakovaF g α` belongs to $\mathcal{M}^\#$ if and only if $g$ belongs to $\mathcal{M}^\#$
(both sides automatically require $g$ to be bent). -/
theorem inCompletedMM_korsakova_iff (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    InCompletedMM (korsakovaF g α) ↔ InCompletedMM g := by
  constructor
  · intro hkMM
    have hg : IsBent g := isBent_of_isBent_korsakova hkMM.isBent
    have hh : IsBent (fun z ↦ g z + dotProduct α z) := isBent_add_dotProduct hg α
    rw [korsakovaF_eq_concat4] at hkMM
    obtain ⟨V, hVg, _, hVdim⟩ := (inCompletedMM_concat4_ghg_succ_iff hg hh).mp hkMM
    exact (inCompletedMM_iff_exists_isMSubspace hg).mpr ⟨V, hVg, hVdim⟩
  · intro hgMM
    have hg : IsBent g := hgMM.isBent
    have hh : IsBent (fun z ↦ g z + dotProduct α z) := isBent_add_dotProduct hg α
    obtain ⟨V, hVg, hVdim⟩ := (inCompletedMM_iff_exists_isMSubspace hg).mp hgMM
    have hVh : IsMSubspace (fun z ↦ g z + dotProduct α z) V := by
      have hfn : (fun z ↦ g z + (dotLinearMap α).toAffineMap z) =
          fun z ↦ g z + dotProduct α z := funext fun _ ↦ rfl
      rw [← hfn]
      exact (isMSubspace_add_affine g (dotLinearMap α).toAffineMap V).mpr hVg
    rw [korsakovaF_eq_concat4]
    exact (inCompletedMM_concat4_ghg_succ_iff hg hh).mpr ⟨V, hVg, hVh, hVdim⟩

/-- `korsakovaF' g α` belongs to $\mathcal{M}^\#$ if and only if $g$ belongs to
$\mathcal{M}^\#$. -/
theorem inCompletedMM_korsakova'_iff (g : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) :
    InCompletedMM (korsakovaF' g α) ↔ InCompletedMM g :=
  (inCompletedMM_iff_of_isEAEquiv (isEAEquiv_korsakovaF_korsakovaF' g α)).symm.trans
    (inCompletedMM_korsakova_iff g α)

end KorsakovaConstruction

/-! ### Direct Sums of Boolean Functions and Explicit $10$-Variable Cubic Bent Function -/

section DirectSumWalsh

/-- Restriction of a vector in $\mathbb{F}_2^{m + k}$ to its first $m$ coordinates. -/
def firstBlock {m k : ℕ} (w : Fin (m + k) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ w (i.castAdd k)

/-- Definitional unfolding of `firstBlock`. -/
lemma firstBlock_def {m k : ℕ} (w : Fin (m + k) → ZMod 2) :
    firstBlock w = fun i : Fin m ↦ w (i.castAdd k) := by
  unfold firstBlock; rfl

/-- Pointwise evaluation of `firstBlock`. -/
@[simp, grind =]
lemma firstBlock_apply {m k : ℕ} (w : Fin (m + k) → ZMod 2) (i : Fin m) :
    firstBlock w i = w (i.castAdd k) := by
  rw [firstBlock_def]

@[simp]
lemma firstBlock_add {m k : ℕ} (u v : Fin (m + k) → ZMod 2) :
    firstBlock (u + v) = firstBlock u + firstBlock v := by
  ext i
  simp

@[simp]
lemma firstBlock_zero {m k : ℕ} : firstBlock (0 : Fin (m + k) → ZMod 2) = 0 := by
  ext i
  simp

/-- Restriction of a vector in $\mathbb{F}_2^{m + k}$ to its last $k$ coordinates. -/
def lastBlock {m k : ℕ} (w : Fin (m + k) → ZMod 2) : Fin k → ZMod 2 :=
  fun j ↦ w (Fin.natAdd m j)

/-- Definitional unfolding of `lastBlock`. -/
lemma lastBlock_def {m k : ℕ} (w : Fin (m + k) → ZMod 2) :
    lastBlock w = fun j : Fin k ↦ w (Fin.natAdd m j) := by
  unfold lastBlock; rfl

/-- Pointwise evaluation of `lastBlock`. -/
@[simp, grind =]
lemma lastBlock_apply {m k : ℕ} (w : Fin (m + k) → ZMod 2) (j : Fin k) :
    lastBlock w j = w (Fin.natAdd m j) := by
  rw [lastBlock_def]

@[simp]
lemma lastBlock_add {m k : ℕ} (u v : Fin (m + k) → ZMod 2) :
    lastBlock (u + v) = lastBlock u + lastBlock v := by
  ext j
  simp

@[simp]
lemma lastBlock_zero {m k : ℕ} : lastBlock (0 : Fin (m + k) → ZMod 2) = 0 := by
  ext j
  simp

private lemma firstBlock_addCases {m k : ℕ} (x : Fin m → ZMod 2) (y : Fin k → ZMod 2) :
    firstBlock (Fin.addCases x y) = x := by
  ext i
  rw [firstBlock_apply, Fin.addCases_left]

private lemma lastBlock_addCases {m k : ℕ} (x : Fin m → ZMod 2) (y : Fin k → ZMod 2) :
    lastBlock (Fin.addCases x y) = y := by
  ext j
  rw [lastBlock_apply, Fin.addCases_right]

/-- The Walsh–Hadamard transform of a direct sum $f(x, y) = g_1(x) + g_2(y)$ factors as
$W_f(\omega_1, \omega_2) = W_{g_1}(\omega_1) \, W_{g_2}(\omega_2)$. -/
theorem walshTransform_directSum {m k : ℕ}
    (g₁ : (Fin m → ZMod 2) → ZMod 2) (g₂ : (Fin k → ZMod 2) → ZMod 2)
    (ω : Fin (m + k) → ZMod 2) :
    walshTransform (fun w ↦ g₁ (firstBlock w) + g₂ (lastBlock w)) ω =
      walshTransform g₁ (firstBlock ω) * walshTransform g₂ (lastBlock ω) := by
  let e : ((Fin m → ZMod 2) × (Fin k → ZMod 2)) ≃ (Fin (m + k) → ZMod 2) :=
    { toFun := fun p ↦ Fin.addCases p.1 p.2
      invFun := fun w ↦ (firstBlock w, lastBlock w)
      left_inv := fun ⟨x, y⟩ ↦ by
        ext i <;> simp
      right_inv := fun w ↦ by
        ext i
        refine Fin.addCases (fun j ↦ by simp) (fun j ↦ by simp) i }
  have hfirst : ∀ x y, firstBlock (e (x, y)) = x := fun x y ↦ by
    ext i; simp [e]
  have hlast : ∀ x y, lastBlock (e (x, y)) = y := fun x y ↦ by
    ext j; simp [e]
  have hdot : ∀ x y, dotProduct ω (e (x, y)) =
      dotProduct (firstBlock ω) x + dotProduct (lastBlock ω) y := fun x y ↦ by
    simp only [e, dotProduct, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
  rw [walshTransform_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : (∑ x : Fin m → ZMod 2, ∑ y : Fin k → ZMod 2,
      (-1 : ℤ) ^ ((g₁ (firstBlock (e (x, y))) + g₂ (lastBlock (e (x, y)))) +
        dotProduct ω (e (x, y))).val) =
      ∑ x : Fin m → ZMod 2, ∑ y : Fin k → ZMod 2,
        (-1 : ℤ) ^ (g₁ x + dotProduct (firstBlock ω) x).val *
          (-1 : ℤ) ^ (g₂ y + dotProduct (lastBlock ω) y).val := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hfirst, hlast, hdot, ← neg_one_pow_add_zmod2]
    congr 2
    ring
  rw [hterm, walshTransform_def, walshTransform_def, Finset.sum_mul_sum]

/-- The direct sum $f(x, y) = g_1(x) + g_2(y)$ of two bent functions is bent. -/
theorem isBent_directSum {m k : ℕ}
    {g₁ : (Fin m → ZMod 2) → ZMod 2} {g₂ : (Fin k → ZMod 2) → ZMod 2}
    (hg₁ : IsBent g₁) (hg₂ : IsBent g₂) :
    IsBent (fun w : Fin (m + k) → ZMod 2 ↦ g₁ (firstBlock w) + g₂ (lastBlock w)) := by
  have heven : Even (m + k) := by
    rcases hg₁.1 with ⟨m', rfl⟩
    rcases hg₂.1 with ⟨k', rfl⟩
    exact ⟨m' + k', by ring⟩
  refine ⟨heven, fun ω ↦ ?_⟩
  rw [walshTransform_directSum, abs_mul, hg₁.2 (firstBlock ω), hg₂.2 (lastBlock ω), ← pow_add]
  have hdiv : m / 2 + k / 2 = (m + k) / 2 := by
    rcases hg₁.1 with ⟨m', rfl⟩
    rcases hg₂.1 with ⟨k', rfl⟩
    omega
  rw [hdiv]

/-- The Walsh–Hadamard dual of a bent direct sum $f(x, y) = g_1(x) + g_2(y)$ satisfies
$f^*(\omega_1, \omega_2) = g_1^*(\omega_1) + g_2^*(\omega_2)$. -/
theorem bentDual_directSum {m k : ℕ}
    {g₁ : (Fin m → ZMod 2) → ZMod 2} {g₂ : (Fin k → ZMod 2) → ZMod 2}
    (hg₁ : IsBent g₁) (hg₂ : IsBent g₂) (ω : Fin (m + k) → ZMod 2) :
    bentDual (fun w : Fin (m + k) → ZMod 2 ↦ g₁ (firstBlock w) + g₂ (lastBlock w)) ω =
      bentDual g₁ (firstBlock ω) + bentDual g₂ (lastBlock ω) := by
  have hf := isBent_directSum hg₁ hg₂
  have h1 := walshTransform_eq_two_pow_mul_bentDual hf ω
  have h2 := walshTransform_directSum g₁ g₂ ω
  rw [walshTransform_eq_two_pow_mul_bentDual hg₁ (firstBlock ω),
    walshTransform_eq_two_pow_mul_bentDual hg₂ (lastBlock ω)] at h2
  have hdiv : m / 2 + k / 2 = (m + k) / 2 := by
    rcases hg₁.1 with ⟨m', rfl⟩
    rcases hg₂.1 with ⟨k', rfl⟩
    omega
  have hrhs : ((2 : ℤ) ^ (m / 2) * (-1 : ℤ) ^ (bentDual g₁ (firstBlock ω)).val) *
      ((2 : ℤ) ^ (k / 2) * (-1 : ℤ) ^ (bentDual g₂ (lastBlock ω)).val) =
      (2 : ℤ) ^ ((m + k) / 2) *
        (-1 : ℤ) ^ (bentDual g₁ (firstBlock ω) + bentDual g₂ (lastBlock ω)).val := by
    rw [← hdiv, pow_add, neg_one_pow_add_zmod2]
    ring
  rw [h1, hrhs] at h2
  have hpow_ne : (2 : ℤ) ^ ((m + k) / 2) ≠ 0 := by positivity
  have hpow_eq := mul_left_cancel₀ hpow_ne h2
  generalize bentDual
    (fun w : Fin (m + k) → ZMod 2 ↦ g₁ (firstBlock w) + g₂ (lastBlock w)) ω = a at hpow_eq
  generalize bentDual g₁ (firstBlock ω) + bentDual g₂ (lastBlock ω) = b at hpow_eq
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hpow_eq (by decide)

end DirectSumWalsh

section CubicBent10

/-- First $4$-variable quadratic bent form $x_0 x_1 + x_0 x_3 + x_1 x_2$. -/
def cubicQ1 (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * x 1 + x 0 * x 3 + x 1 * x 2

/-- Definitional unfolding of `cubicQ1`. -/
lemma cubicQ1_def (x : Fin 4 → ZMod 2) :
    cubicQ1 x = x 0 * x 1 + x 0 * x 3 + x 1 * x 2 := by
  unfold cubicQ1; rfl

/-- Second $4$-variable quadratic bent form $x_0 x_2 + x_0 x_3 + x_1 x_2$. -/
def cubicQ2 (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * x 2 + x 0 * x 3 + x 1 * x 2

/-- Definitional unfolding of `cubicQ2`. -/
lemma cubicQ2_def (x : Fin 4 → ZMod 2) :
    cubicQ2 x = x 0 * x 2 + x 0 * x 3 + x 1 * x 2 := by
  unfold cubicQ2; rfl

/-- Third $4$-variable quadratic bent form $x_0 x_1 + x_1 x_3 + x_2 x_3$. -/
def cubicQ3 (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * x 1 + x 1 * x 3 + x 2 * x 3

/-- Definitional unfolding of `cubicQ3`. -/
lemma cubicQ3_def (x : Fin 4 → ZMod 2) :
    cubicQ3 x = x 0 * x 1 + x 1 * x 3 + x 2 * x 3 := by
  unfold cubicQ3; rfl

/-- Fourth $4$-variable quadratic bent form $x_0 x_2 + x_1 x_3 + x_2 x_3$. -/
def cubicQ4 (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 * x 2 + x 1 * x 3 + x 2 * x 3

/-- Definitional unfolding of `cubicQ4`. -/
lemma cubicQ4_def (x : Fin 4 → ZMod 2) :
    cubicQ4 x = x 0 * x 2 + x 1 * x 3 + x 2 * x 3 := by
  unfold cubicQ4; rfl

/-- First $8$-variable quadratic component $f_1(x, y) = q_1(x) + q_1(y)$. -/
def cubicComp1 (w : Fin 8 → ZMod 2) : ZMod 2 :=
  cubicQ1 (firstBlock (m := 4) (k := 4) w) + cubicQ1 (lastBlock (m := 4) (k := 4) w)

/-- Definitional unfolding of `cubicComp1`. -/
lemma cubicComp1_def (w : Fin 8 → ZMod 2) :
    cubicComp1 w =
      cubicQ1 (firstBlock (m := 4) (k := 4) w) + cubicQ1 (lastBlock (m := 4) (k := 4) w) := by
  unfold cubicComp1; rfl

/-- Second $8$-variable quadratic component $f_2(x, y) = q_2(x) + q_3(y)$. -/
def cubicComp2 (w : Fin 8 → ZMod 2) : ZMod 2 :=
  cubicQ2 (firstBlock (m := 4) (k := 4) w) + cubicQ3 (lastBlock (m := 4) (k := 4) w)

/-- Definitional unfolding of `cubicComp2`. -/
lemma cubicComp2_def (w : Fin 8 → ZMod 2) :
    cubicComp2 w =
      cubicQ2 (firstBlock (m := 4) (k := 4) w) + cubicQ3 (lastBlock (m := 4) (k := 4) w) := by
  unfold cubicComp2; rfl

/-- Third $8$-variable quadratic component $f_3(x, y) = q_3(x) + q_2(y)$. -/
def cubicComp3 (w : Fin 8 → ZMod 2) : ZMod 2 :=
  cubicQ3 (firstBlock (m := 4) (k := 4) w) + cubicQ2 (lastBlock (m := 4) (k := 4) w)

/-- Definitional unfolding of `cubicComp3`. -/
lemma cubicComp3_def (w : Fin 8 → ZMod 2) :
    cubicComp3 w =
      cubicQ3 (firstBlock (m := 4) (k := 4) w) + cubicQ2 (lastBlock (m := 4) (k := 4) w) := by
  unfold cubicComp3; rfl

/-- Fourth $8$-variable quadratic component $f_4(x, y) = q_4(x) + q_4(y) + 1$. -/
def cubicComp4 (w : Fin 8 → ZMod 2) : ZMod 2 :=
  cubicQ4 (firstBlock (m := 4) (k := 4) w) + cubicQ4 (lastBlock (m := 4) (k := 4) w) + 1

/-- Definitional unfolding of `cubicComp4`. -/
lemma cubicComp4_def (w : Fin 8 → ZMod 2) :
    cubicComp4 w =
      cubicQ4 (firstBlock (m := 4) (k := 4) w) + cubicQ4 (lastBlock (m := 4) (k := 4) w) + 1 := by
  unfold cubicComp4; rfl

/-- Explicit $10$-variable cubic bent function outside $\mathcal{M}^\#$, formed as the
four-function concatenation $f_1 \Vert f_2 \Vert f_3 \Vert f_4$. -/
def cubicBent10 : (Fin 10 → ZMod 2) → ZMod 2 :=
  concat4 cubicComp1 cubicComp2 cubicComp3 cubicComp4

/-- Definitional unfolding of `cubicBent10`. -/
lemma cubicBent10_def :
    cubicBent10 = concat4 cubicComp1 cubicComp2 cubicComp3 cubicComp4 := by
  unfold cubicBent10; rfl

private lemma sum_zmod2_int (g : ZMod 2 → ℤ) : (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide)]

private lemma walshTransform_fin4_eq (f : (Fin 4 → ZMod 2) → ZMod 2) (w0 w1 w2 w3 : ZMod 2) :
    walshTransform f ![w0, w1, w2, w3] =
      ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2, ∑ d : ZMod 2,
        (-1 : ℤ) ^ (f ![a, b, c, d] + (w0 * a + w1 * b + w2 * c + w3 * d)).val := by
  let e : (ZMod 2 × (ZMod 2 × (ZMod 2 × ZMod 2))) ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun x ↦ (x 0, x 1, x 2, x 3)
      left_inv := fun ⟨a, b, c, d⟩ ↦ rfl
      right_inv := fun x ↦ by
        ext i
        fin_cases i <;> rfl }
  rw [walshTransform_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  congr 3
  simp [e, dotProduct, Fin.sum_univ_four]

private lemma fin4_eq_vec (ω : Fin 4 → ZMod 2) :
    ω = ![ω 0, ω 1, ω 2, ω 3] := by
  ext i
  fin_cases i <;> rfl

private lemma walshTransform_cubicQ1 (w0 w1 w2 w3 : ZMod 2) :
    walshTransform cubicQ1 ![w0, w1, w2, w3] =
      4 * (-1 : ℤ) ^ (w1 * w2 + w0 * w3 + w2 * w3).val := by
  rw [walshTransform_fin4_eq]
  simp_rw [cubicQ1_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sum_zmod2_int]
  fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> decide

private lemma walshTransform_cubicQ2 (w0 w1 w2 w3 : ZMod 2) :
    walshTransform cubicQ2 ![w0, w1, w2, w3] =
      4 * (-1 : ℤ) ^ (w1 * w2 + w0 * w3 + w1 * w3).val := by
  rw [walshTransform_fin4_eq]
  simp_rw [cubicQ2_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sum_zmod2_int]
  fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> decide

private lemma walshTransform_cubicQ3 (w0 w1 w2 w3 : ZMod 2) :
    walshTransform cubicQ3 ![w0, w1, w2, w3] =
      4 * (-1 : ℤ) ^ (w0 * w1 + w0 * w2 + w2 * w3).val := by
  rw [walshTransform_fin4_eq]
  simp_rw [cubicQ3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sum_zmod2_int]
  fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> decide

private lemma walshTransform_cubicQ4 (w0 w1 w2 w3 : ZMod 2) :
    walshTransform cubicQ4 ![w0, w1, w2, w3] =
      4 * (-1 : ℤ) ^ (w0 * w1 + w0 * w2 + w1 * w3).val := by
  rw [walshTransform_fin4_eq]
  simp_rw [cubicQ4_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, sum_zmod2_int]
  fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> fin_cases w3 <;> decide

private lemma bentDual_of_walsh_eq_four_mul {f : (Fin 4 → ZMod 2) → ZMod 2}
    {ω : Fin 4 → ZMod 2} {d : ZMod 2} (h : walshTransform f ω = 4 * (-1 : ℤ) ^ d.val) :
    bentDual f ω = d := by
  rw [bentDual_def, h]
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;> decide

private lemma isBent_of_walsh_eq_four_mul {f : (Fin 4 → ZMod 2) → ZMod 2}
    (h : ∀ w0 w1 w2 w3 : ZMod 2, ∃ d : ZMod 2, walshTransform f ![w0, w1, w2, w3] =
      4 * (-1 : ℤ) ^ d.val) :
    IsBent f := by
  refine ⟨⟨2, rfl⟩, fun ω ↦ ?_⟩
  rw [fin4_eq_vec ω]
  obtain ⟨d, hd⟩ := h (ω 0) (ω 1) (ω 2) (ω 3)
  rw [hd]
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;> decide

private lemma isBent_cubicQ1 : IsBent cubicQ1 :=
  isBent_of_walsh_eq_four_mul fun w0 w1 w2 w3 ↦ ⟨_, walshTransform_cubicQ1 w0 w1 w2 w3⟩

private lemma isBent_cubicQ2 : IsBent cubicQ2 :=
  isBent_of_walsh_eq_four_mul fun w0 w1 w2 w3 ↦ ⟨_, walshTransform_cubicQ2 w0 w1 w2 w3⟩

private lemma isBent_cubicQ3 : IsBent cubicQ3 :=
  isBent_of_walsh_eq_four_mul fun w0 w1 w2 w3 ↦ ⟨_, walshTransform_cubicQ3 w0 w1 w2 w3⟩

private lemma isBent_cubicQ4 : IsBent cubicQ4 :=
  isBent_of_walsh_eq_four_mul fun w0 w1 w2 w3 ↦ ⟨_, walshTransform_cubicQ4 w0 w1 w2 w3⟩

private lemma bentDual_cubicQ_sum (ω : Fin 4 → ZMod 2) :
    bentDual cubicQ1 ω + bentDual cubicQ2 ω + bentDual cubicQ3 ω + bentDual cubicQ4 ω = 0 := by
  rw [fin4_eq_vec ω]
  rw [bentDual_of_walsh_eq_four_mul (walshTransform_cubicQ1 (ω 0) (ω 1) (ω 2) (ω 3)),
    bentDual_of_walsh_eq_four_mul (walshTransform_cubicQ2 (ω 0) (ω 1) (ω 2) (ω 3)),
    bentDual_of_walsh_eq_four_mul (walshTransform_cubicQ3 (ω 0) (ω 1) (ω 2) (ω 3)),
    bentDual_of_walsh_eq_four_mul (walshTransform_cubicQ4 (ω 0) (ω 1) (ω 2) (ω 3))]
  have hp : (ω 1 * ω 2 + ω 0 * ω 3 + ω 2 * ω 3) + (ω 1 * ω 2 + ω 0 * ω 3 + ω 1 * ω 3) +
      (ω 0 * ω 1 + ω 0 * ω 2 + ω 2 * ω 3) + (ω 0 * ω 1 + ω 0 * ω 2 + ω 1 * ω 3) =
      2 * (ω 0 * ω 1 + ω 0 * ω 2 + ω 0 * ω 3 + ω 1 * ω 2 + ω 1 * ω 3 + ω 2 * ω 3) := by ring
  rw [hp, zmod2_two_mul]

private lemma cubicComp1_eq_fun :
    cubicComp1 = fun w : Fin (4 + 4) → ZMod 2 ↦ cubicQ1 (firstBlock w) + cubicQ1 (lastBlock w) :=
  funext cubicComp1_def

private lemma cubicComp2_eq_fun :
    cubicComp2 = fun w : Fin (4 + 4) → ZMod 2 ↦ cubicQ2 (firstBlock w) + cubicQ3 (lastBlock w) :=
  funext cubicComp2_def

private lemma cubicComp3_eq_fun :
    cubicComp3 = fun w : Fin (4 + 4) → ZMod 2 ↦ cubicQ3 (firstBlock w) + cubicQ2 (lastBlock w) :=
  funext cubicComp3_def

private lemma cubicComp4_eq_fun :
    cubicComp4 = fun w : Fin (4 + 4) → ZMod 2 ↦
      (cubicQ4 (firstBlock w) + cubicQ4 (lastBlock w)) + 1 :=
  funext cubicComp4_def

private lemma isBent_cubicComp1 : IsBent cubicComp1 := by
  rw [cubicComp1_eq_fun]
  exact isBent_directSum isBent_cubicQ1 isBent_cubicQ1

private lemma isBent_cubicComp2 : IsBent cubicComp2 := by
  rw [cubicComp2_eq_fun]
  exact isBent_directSum isBent_cubicQ2 isBent_cubicQ3

private lemma isBent_cubicComp3 : IsBent cubicComp3 := by
  rw [cubicComp3_eq_fun]
  exact isBent_directSum isBent_cubicQ3 isBent_cubicQ2

private lemma isBent_cubicComp4 : IsBent cubicComp4 := by
  rw [cubicComp4_eq_fun]
  exact isBent_add_one (isBent_directSum isBent_cubicQ4 isBent_cubicQ4)

/-- The explicit $10$-variable function `cubicBent10` is bent. -/
theorem isBent_cubicBent10 : IsBent cubicBent10 := by
  rw [cubicBent10_def]
  refine (isBent_concat4_iff_dual_sum isBent_cubicComp1 isBent_cubicComp2
    isBent_cubicComp3 isBent_cubicComp4).mpr fun ω ↦ ?_
  let x : Fin 4 → ZMod 2 := firstBlock (m := 4) (k := 4) ω
  let y : Fin 4 → ZMod 2 := lastBlock (m := 4) (k := 4) ω
  have h1 : bentDual cubicComp1 ω = bentDual cubicQ1 x + bentDual cubicQ1 y := by
    rw [cubicComp1_eq_fun]
    exact bentDual_directSum isBent_cubicQ1 isBent_cubicQ1 ω
  have h2 : bentDual cubicComp2 ω = bentDual cubicQ2 x + bentDual cubicQ3 y := by
    rw [cubicComp2_eq_fun]
    exact bentDual_directSum isBent_cubicQ2 isBent_cubicQ3 ω
  have h3 : bentDual cubicComp3 ω = bentDual cubicQ3 x + bentDual cubicQ2 y := by
    rw [cubicComp3_eq_fun]
    exact bentDual_directSum isBent_cubicQ3 isBent_cubicQ2 ω
  have h4 : bentDual cubicComp4 ω = bentDual cubicQ4 x + bentDual cubicQ4 y + 1 := by
    have hb : IsBent (fun w : Fin (4 + 4) → ZMod 2 ↦
        cubicQ4 (firstBlock w) + cubicQ4 (lastBlock w)) :=
      isBent_directSum isBent_cubicQ4 isBent_cubicQ4
    rw [cubicComp4_eq_fun, bentDual_add_one hb ω,
      bentDual_directSum isBent_cubicQ4 isBent_cubicQ4 ω]
  rw [h1, h2, h3, h4]
  have hf := bentDual_cubicQ_sum x
  have hl := bentDual_cubicQ_sum y
  calc
    (bentDual cubicQ1 x + bentDual cubicQ1 y) + (bentDual cubicQ2 x + bentDual cubicQ3 y) +
        (bentDual cubicQ3 x + bentDual cubicQ2 y) +
        (bentDual cubicQ4 x + bentDual cubicQ4 y + 1)
      = (bentDual cubicQ1 x + bentDual cubicQ2 x + bentDual cubicQ3 x + bentDual cubicQ4 x) +
        (bentDual cubicQ1 y + bentDual cubicQ2 y + bentDual cubicQ3 y + bentDual cubicQ4 y) +
        1 := by ring
    _ = 0 + 0 + 1 := by rw [hf, hl]
    _ = 1 := by ring

private noncomputable def indVec {m : ℕ} (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma indVec_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    indVec S i = if i ∈ S then 1 else 0 := by
  classical
  simp only [indVec]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hia : i = a
    · subst hia
      simp [ha]
    · simp [hia, Ne.symm hia]

private lemma indVec_injective {m : ℕ} : Function.Injective (indVec (m := m)) := by
  intro S₁ S₂ h
  ext i
  have hi := congrArg (fun f : Fin m →₀ ℕ ↦ f i) h
  rw [indVec_apply, indVec_apply] at hi
  by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all

private lemma indVec_sum {m : ℕ} (S : Finset (Fin m)) :
    (indVec S).sum (fun _ e ↦ e) = S.card := by
  classical
  simp only [indVec]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha]
    ring

private lemma prod_X_eq_monomial_indVec {m : ℕ} (S : Finset (Fin m)) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod 2))) =
      MvPolynomial.monomial (indVec S) 1 := by
  classical
  simp only [indVec]
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private def cubic10Supports : List (Finset (Fin 10)) :=
  [ {0, 1}, {1, 2}, {0, 3}, {4, 5}, {5, 6}, {4, 7},
    {0, 1, 8}, {0, 2, 8}, {5, 6, 8}, {4, 7, 8}, {5, 7, 8}, {6, 7, 8},
    {1, 2, 9}, {0, 3, 9}, {1, 3, 9}, {2, 3, 9}, {4, 5, 9}, {4, 6, 9},
    {8, 9} ]

private lemma cubic10Supports_nodup : cubic10Supports.Nodup := by
  decide

private noncomputable def cubic10Poly : MvPolynomial (Fin 10) (ZMod 2) :=
  ∑ S ∈ cubic10Supports.toFinset, MvPolynomial.monomial (indVec S) 1

private lemma cubic10Poly_coeff (m : Fin 10 →₀ ℕ) :
    cubic10Poly.coeff m =
      if m ∈ cubic10Supports.toFinset.image indVec then 1 else 0 := by
  classical
  simp only [cubic10Poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have heq : (∑ S ∈ cubic10Supports.toFinset, if indVec S = m then (1 : ZMod 2) else 0) =
      ∑ T ∈ cubic10Supports.toFinset.image indVec, if T = m then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_image (fun x _ y _ h ↦ indVec_injective h)]
  rw [heq]
  simp

private lemma cubic10Poly_support :
    cubic10Poly.support = cubic10Supports.toFinset.image indVec := by
  ext m
  rw [MvPolynomial.mem_support_iff, cubic10Poly_coeff]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

private lemma isMultilinearPoly_cubic10Poly : BooleanFunction.IsMultilinearPoly cubic10Poly := by
  rw [BooleanFunction.isMultilinearPoly_iff]
  intro m hm i
  rw [cubic10Poly_support, Finset.mem_image] at hm
  rcases hm with ⟨S, _, rfl⟩
  rw [indVec_apply]
  split_ifs <;> omega

private lemma totalDegree_cubic10Poly : cubic10Poly.totalDegree = 3 := by
  apply le_antisymm
  · refine MvPolynomial.totalDegree_finsetSum_le fun S hS ↦ ?_
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    change (indVec S).sum (fun _ e ↦ e) ≤ 3
    rw [indVec_sum, List.mem_toFinset] at *
    have hall : cubic10Supports.all (fun T ↦ decide (T.card ≤ 3)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall S hS)
  · have hm : indVec ({0, 1, 8} : Finset (Fin 10)) ∈ cubic10Poly.support := by
      rw [cubic10Poly_support, Finset.mem_image]
      exact ⟨{0, 1, 8}, List.mem_toFinset.mpr (by decide), rfl⟩
    calc
      3 = ({0, 1, 8} : Finset (Fin 10)).card := by decide
      _ = (indVec ({0, 1, 8} : Finset (Fin 10))).sum (fun _ e ↦ e) := (indVec_sum _).symm
      _ ≤ cubic10Poly.totalDegree := MvPolynomial.le_totalDegree hm

private lemma cubic10Poly_eval (w : Fin 10 → ZMod 2) :
    MvPolynomial.eval w cubic10Poly = cubicBent10 w := by
  have heq : cubic10Poly =
      ∑ S ∈ cubic10Supports.toFinset,
        ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin 10) (ZMod 2)) := by
    simp only [cubic10Poly]
    exact Finset.sum_congr rfl fun S _ ↦ (prod_X_eq_monomial_indVec S).symm
  rw [heq, map_sum, List.sum_toFinset _ cubic10Supports_nodup]
  simp only [cubic10Supports, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  simp only [map_prod, MvPolynomial.eval_X]
  have hprod2 : ∀ a b : Fin 10, a ≠ b → (∏ i ∈ ({a, b} : Finset (Fin 10)), w i) = w a * w b :=
    fun a b hab ↦ by rw [Finset.prod_pair hab]
  have hprod3 : ∀ a b c : Fin 10, a ≠ b → a ≠ c → b ≠ c →
      (∏ i ∈ ({a, b, c} : Finset (Fin 10)), w i) = w a * (w b * w c) :=
    fun a b c hab hac hbc ↦ by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
  rw [hprod2 0 1 (by decide), hprod2 1 2 (by decide), hprod2 0 3 (by decide),
    hprod2 4 5 (by decide), hprod2 5 6 (by decide), hprod2 4 7 (by decide),
    hprod3 0 1 8 (by decide) (by decide) (by decide),
    hprod3 0 2 8 (by decide) (by decide) (by decide),
    hprod3 5 6 8 (by decide) (by decide) (by decide),
    hprod3 4 7 8 (by decide) (by decide) (by decide),
    hprod3 5 7 8 (by decide) (by decide) (by decide),
    hprod3 6 7 8 (by decide) (by decide) (by decide),
    hprod3 1 2 9 (by decide) (by decide) (by decide),
    hprod3 0 3 9 (by decide) (by decide) (by decide),
    hprod3 1 3 9 (by decide) (by decide) (by decide),
    hprod3 2 3 9 (by decide) (by decide) (by decide),
    hprod3 4 5 9 (by decide) (by decide) (by decide),
    hprod3 4 6 9 (by decide) (by decide) (by decide),
    hprod2 8 9 (by decide)]
  rw [cubicBent10_def, concat4_def]
  dsimp only
  let z := Fin.init (Fin.init w)
  have hc1 : cubicComp1 z = w 0 * w 1 + w 0 * w 3 + w 1 * w 2 +
      (w 4 * w 5 + w 4 * w 7 + w 5 * w 6) := rfl
  have hc2 : cubicComp2 z = w 0 * w 2 + w 0 * w 3 + w 1 * w 2 +
      (w 4 * w 5 + w 5 * w 7 + w 6 * w 7) := rfl
  have hc3 : cubicComp3 z = w 0 * w 1 + w 1 * w 3 + w 2 * w 3 +
      (w 4 * w 6 + w 4 * w 7 + w 5 * w 6) := rfl
  have hc4 : cubicComp4 z = w 0 * w 2 + w 1 * w 3 + w 2 * w 3 +
      (w 4 * w 6 + w 5 * w 7 + w 6 * w 7) + 1 := rfl
  change _ = cubicComp1 z +
    w 8 * w 9 * (cubicComp1 z + cubicComp2 z + cubicComp3 z + cubicComp4 z) +
    w 8 * (cubicComp1 z + cubicComp2 z) + w 9 * (cubicComp1 z + cubicComp3 z)
  rw [hc1, hc2, hc3, hc4]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hsum4 : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
      (w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 5 * w 7 + w 6 * w 7)) +
      (w 0 * w 1 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 4 * w 7 + w 5 * w 6)) +
      (w 0 * w 2 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 5 * w 7 + w 6 * w 7) + 1) = 1 := by
    have hp : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
        (w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 5 * w 7 + w 6 * w 7)) +
        (w 0 * w 1 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 4 * w 7 + w 5 * w 6)) +
        (w 0 * w 2 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 5 * w 7 + w 6 * w 7) + 1) =
        1 + 2 * (w 0 * w 1 + w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + w 1 * w 3 + w 2 * w 3 +
          w 4 * w 5 + w 4 * w 6 + w 4 * w 7 + w 5 * w 6 + w 5 * w 7 + w 6 * w 7) := by ring
    rw [hp, h2, zero_mul, add_zero]
  have hdiff12 : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
      (w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 5 * w 7 + w 6 * w 7)) =
      w 0 * w 1 + w 0 * w 2 + w 5 * w 6 + w 4 * w 7 + w 5 * w 7 + w 6 * w 7 := by
    have hp : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
        (w 0 * w 2 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 5 * w 7 + w 6 * w 7)) =
        (w 0 * w 1 + w 0 * w 2 + w 5 * w 6 + w 4 * w 7 + w 5 * w 7 + w 6 * w 7) +
          2 * (w 0 * w 3 + w 1 * w 2 + w 4 * w 5) := by ring
    rw [hp, h2, zero_mul, add_zero]
  have hdiff13 : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
      (w 0 * w 1 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 4 * w 7 + w 5 * w 6)) =
      w 1 * w 2 + w 0 * w 3 + w 1 * w 3 + w 2 * w 3 + w 4 * w 5 + w 4 * w 6 := by
    have hp : (w 0 * w 1 + w 0 * w 3 + w 1 * w 2 + (w 4 * w 5 + w 4 * w 7 + w 5 * w 6)) +
        (w 0 * w 1 + w 1 * w 3 + w 2 * w 3 + (w 4 * w 6 + w 4 * w 7 + w 5 * w 6)) =
        (w 1 * w 2 + w 0 * w 3 + w 1 * w 3 + w 2 * w 3 + w 4 * w 5 + w 4 * w 6) +
          2 * (w 0 * w 1 + w 4 * w 7 + w 5 * w 6) := by ring
    rw [hp, h2, zero_mul, add_zero]
  rw [hsum4, hdiff12, hdiff13]
  ring

/-- The algebraic degree of `cubicBent10` equals $3$. -/
theorem algDeg_cubicBent10 : algDeg cubicBent10 = 3 := by
  rw [show cubicBent10 = fun w ↦ MvPolynomial.eval w cubic10Poly from
    funext fun w ↦ (cubic10Poly_eval w).symm]
  rw [algDeg_eq_of_isMultilinearPoly isMultilinearPoly_cubic10Poly, totalDegree_cubic10Poly]

private lemma secondDeriv_coord_mul {m : ℕ} (i j : Fin m) (u v x : Fin m → ZMod 2) :
    secondDeriv u v (fun z ↦ z i * z j) x = u i * v j + v i * u j := by
  simp only [secondDeriv_apply, Pi.add_apply]
  have hp : x i * x j + (x i + v i) * (x j + v j) + (x i + u i) * (x j + u j) +
      (x i + u i + v i) * (x j + u j + v j) =
      (u i * v j + v i * u j) +
        2 * (2 * x i * x j + x i * u j + x i * v j + u i * x j + v i * x j +
          u i * u j + v i * v j) := by ring
  rw [hp, show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

private lemma secondDeriv_three_mul {m : ℕ} (i₁ j₁ i₂ j₂ i₃ j₃ : Fin m)
    (q : (Fin m → ZMod 2) → ZMod 2)
    (hq : ∀ z, q z = z i₁ * z j₁ + z i₂ * z j₂ + z i₃ * z j₃) (u v x : Fin m → ZMod 2) :
    secondDeriv u v q x =
      u i₁ * v j₁ + v i₁ * u j₁ + u i₂ * v j₂ + v i₂ * u j₂ +
        u i₃ * v j₃ + v i₃ * u j₃ := by
  have hfn : q = (fun z ↦ z i₁ * z j₁) + (fun z ↦ z i₂ * z j₂) + (fun z ↦ z i₃ * z j₃) :=
    funext hq
  rw [hfn, secondDeriv_add, secondDeriv_add]
  simp only [Pi.add_apply, secondDeriv_coord_mul]
  ring

private lemma secondDeriv_cubicQ1_apply (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ1 x =
      u 0 * v 1 + v 0 * u 1 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2 :=
  secondDeriv_three_mul 0 1 0 3 1 2 cubicQ1 cubicQ1_def u v x

private lemma secondDeriv_cubicQ2_apply (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ2 x =
      u 0 * v 2 + v 0 * u 2 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2 :=
  secondDeriv_three_mul 0 2 0 3 1 2 cubicQ2 cubicQ2_def u v x

private lemma secondDeriv_cubicQ3_apply (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ3 x =
      u 0 * v 1 + v 0 * u 1 + u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3 :=
  secondDeriv_three_mul 0 1 1 3 2 3 cubicQ3 cubicQ3_def u v x

private lemma secondDeriv_cubicQ4_apply (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ4 x =
      u 0 * v 2 + v 0 * u 2 + u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3 :=
  secondDeriv_three_mul 0 2 1 3 2 3 cubicQ4 cubicQ4_def u v x

private lemma secondDeriv_cubicQ1 (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ1 x = secondDeriv u v cubicQ1 0 := by
  rw [secondDeriv_cubicQ1_apply, secondDeriv_cubicQ1_apply]

private lemma secondDeriv_cubicQ2 (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ2 x = secondDeriv u v cubicQ2 0 := by
  rw [secondDeriv_cubicQ2_apply, secondDeriv_cubicQ2_apply]

private lemma secondDeriv_cubicQ3 (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ3 x = secondDeriv u v cubicQ3 0 := by
  rw [secondDeriv_cubicQ3_apply, secondDeriv_cubicQ3_apply]

private lemma secondDeriv_cubicQ4 (u v x : Fin 4 → ZMod 2) :
    secondDeriv u v cubicQ4 x = secondDeriv u v cubicQ4 0 := by
  rw [secondDeriv_cubicQ4_apply, secondDeriv_cubicQ4_apply]

private lemma secondDeriv_directSum_add_const
    (qA qB : (Fin 4 → ZMod 2) → ZMod 2) (c : ZMod 2) (u v z : Fin (4 + 4) → ZMod 2) :
    secondDeriv u v (fun w : Fin (4 + 4) → ZMod 2 ↦
        qA (firstBlock w) + qB (lastBlock w) + c) z =
      secondDeriv (firstBlock u) (firstBlock v) qA (firstBlock z) +
        secondDeriv (lastBlock u) (lastBlock v) qB (lastBlock z) := by
  simp only [secondDeriv_apply, firstBlock_add, lastBlock_add]
  have hp : (qA (firstBlock z) + qB (lastBlock z) + c) +
      (qA (firstBlock z + firstBlock v) + qB (lastBlock z + lastBlock v) + c) +
      (qA (firstBlock z + firstBlock u) + qB (lastBlock z + lastBlock u) + c) +
      (qA (firstBlock z + firstBlock u + firstBlock v) +
        qB (lastBlock z + lastBlock u + lastBlock v) + c) =
      (qA (firstBlock z) + qA (firstBlock z + firstBlock v) +
        qA (firstBlock z + firstBlock u) +
        qA (firstBlock z + firstBlock u + firstBlock v)) +
      (qB (lastBlock z) + qB (lastBlock z + lastBlock v) +
        qB (lastBlock z + lastBlock u) +
        qB (lastBlock z + lastBlock u + lastBlock v)) + 4 * c := by ring
  rw [hp, show (4 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

private lemma secondDeriv_cubicComp_const {f : (Fin 8 → ZMod 2) → ZMod 2}
    (qA qB : (Fin 4 → ZMod 2) → ZMod 2) (c : ZMod 2)
    (hf : ∀ w : Fin 8 → ZMod 2,
      f w = qA (firstBlock (m := 4) (k := 4) w) + qB (lastBlock (m := 4) (k := 4) w) + c)
    (hqA : ∀ u v z, secondDeriv u v qA z = secondDeriv u v qA 0)
    (hqB : ∀ u v z, secondDeriv u v qB z = secondDeriv u v qB 0)
    (u v z : Fin (4 + 4) → ZMod 2) :
    secondDeriv u v f z = secondDeriv u v f 0 := by
  have hfn : f = fun w : Fin (4 + 4) → ZMod 2 ↦
      qA (firstBlock w) + qB (lastBlock w) + c := funext hf
  rw [hfn, secondDeriv_directSum_add_const, secondDeriv_directSum_add_const,
    firstBlock_zero, lastBlock_zero, hqA _ _ (firstBlock z), hqB _ _ (lastBlock z)]

private lemma secondDeriv_cubicComp_eq {f : (Fin 8 → ZMod 2) → ZMod 2}
    (qA qB : (Fin 4 → ZMod 2) → ZMod 2) (c : ZMod 2)
    (hf : ∀ w : Fin 8 → ZMod 2,
      f w = qA (firstBlock (m := 4) (k := 4) w) + qB (lastBlock (m := 4) (k := 4) w) + c)
    (u v : Fin (4 + 4) → ZMod 2) :
    secondDeriv u v f 0 =
      secondDeriv (firstBlock u) (firstBlock v) qA 0 +
        secondDeriv (lastBlock u) (lastBlock v) qB 0 := by
  have hfn : f = fun w : Fin (4 + 4) → ZMod 2 ↦
      qA (firstBlock w) + qB (lastBlock w) + c := funext hf
  rw [hfn, secondDeriv_directSum_add_const, firstBlock_zero, lastBlock_zero]

private lemma secondDeriv_eq_zero_of_firstDeriv_add_shift
    {f g : (Fin 8 → ZMod 2) → ZMod 2} {V : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    {a : Fin 8 → ZMod 2}
    (hfg : ∀ v ∈ V, ∀ z, firstDeriv v f z + firstDeriv v g (z + a) = 0)
    (hg_const : ∀ u v z, secondDeriv u v g z = secondDeriv u v g 0)
    {v : Fin 8 → ZMod 2} (hv : v ∈ V) (u : Fin 8 → ZMod 2) :
    secondDeriv u v f 0 + secondDeriv u v g 0 = 0 := by
  have h0 := hfg v hv 0
  rw [zero_add] at h0
  have hu := hfg v hv u
  have hs1 : secondDeriv u v f 0 = firstDeriv v f 0 + firstDeriv v f u := by
    simp only [secondDeriv_apply, firstDeriv_apply, add_assoc, zero_add]
  have hs2 : secondDeriv u v g a = firstDeriv v g a + firstDeriv v g (u + a) := by
    simp only [secondDeriv_apply, firstDeriv_apply, add_assoc]
    rw [show a + u = u + a from add_comm a u, show a + (u + v) = u + (a + v) from by abel]
  rw [← hg_const u v a, hs1, hs2]
  linear_combination h0 + hu

private def basis4 (k i : Fin 4) : ZMod 2 := if i = k then 1 else 0

private lemma basis4_0 :
    basis4 0 0 = 1 ∧ basis4 0 1 = 0 ∧ basis4 0 2 = 0 ∧ basis4 0 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma basis4_1 :
    basis4 1 0 = 0 ∧ basis4 1 1 = 1 ∧ basis4 1 2 = 0 ∧ basis4 1 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma basis4_2 :
    basis4 2 0 = 0 ∧ basis4 2 1 = 0 ∧ basis4 2 2 = 1 ∧ basis4 2 3 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma basis4_3 :
    basis4 3 0 = 0 ∧ basis4 3 1 = 0 ∧ basis4 3 2 = 0 ∧ basis4 3 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma ker_q1_q2_coords {v : Fin 4 → ZMod 2}
    (hv : ∀ u : Fin 4 → ZMod 2, secondDeriv u v cubicQ1 0 + secondDeriv u v cubicQ2 0 = 0) :
    v 0 = 0 ∧ v 1 = v 2 := by
  have hlin : ∀ u : Fin 4 → ZMod 2,
      u 0 * v 1 + v 0 * u 1 + u 0 * v 2 + v 0 * u 2 = 0 := by
    intro u
    have h := hv u
    rw [secondDeriv_cubicQ1_apply, secondDeriv_cubicQ2_apply] at h
    have hp : (u 0 * v 1 + v 0 * u 1 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2) +
        (u 0 * v 2 + v 0 * u 2 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2) =
        (u 0 * v 1 + v 0 * u 1 + u 0 * v 2 + v 0 * u 2) +
          2 * (u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2) := by ring
    rw [hp, zmod2_two_mul, add_zero] at h
    exact h
  have e0 := hlin (basis4 0)
  have e1 := hlin (basis4 1)
  simp only [basis4_0, basis4_1, one_mul, mul_one, zero_mul, mul_zero,
    add_zero, zero_add] at e0 e1
  refine ⟨e1, ?_⟩
  have := congrArg (· + v 2) e0
  rwa [add_assoc, zmod2_add_self, add_zero, zero_add] at this

private lemma ker_q1_q3_eq_zero {v : Fin 4 → ZMod 2}
    (hv : ∀ u : Fin 4 → ZMod 2, secondDeriv u v cubicQ1 0 + secondDeriv u v cubicQ3 0 = 0) :
    v = 0 := by
  have hlin : ∀ u : Fin 4 → ZMod 2,
      u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2 +
        u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3 = 0 := by
    intro u
    have h := hv u
    rw [secondDeriv_cubicQ1_apply, secondDeriv_cubicQ3_apply] at h
    have hp : (u 0 * v 1 + v 0 * u 1 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2) +
        (u 0 * v 1 + v 0 * u 1 + u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3) =
        (u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2 +
          u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3) +
          2 * (u 0 * v 1 + v 0 * u 1) := by ring
    rw [hp, zmod2_two_mul, add_zero] at h
    exact h
  have e0 := hlin (basis4 0)
  have e1 := hlin (basis4 1)
  have e2 := hlin (basis4 2)
  have e3 := hlin (basis4 3)
  simp only [basis4_0, basis4_1, basis4_2, basis4_3,
    zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] at e0 e1 e2 e3
  have hv3 : v 3 = 0 := e0
  have hv2 : v 2 = 0 := by rw [hv3, add_zero] at e1; exact e1
  have hv1 : v 1 = 0 := by rw [hv3, add_zero] at e2; exact e2
  have hv0 : v 0 = 0 := by rw [hv1, hv2, add_zero, add_zero] at e3; exact e3
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3]

private lemma ker_q1_q4_eq_zero {v : Fin 4 → ZMod 2}
    (hv : ∀ u : Fin 4 → ZMod 2, secondDeriv u v cubicQ1 0 + secondDeriv u v cubicQ4 0 = 0) :
    v = 0 := by
  have hlin : ∀ u : Fin 4 → ZMod 2,
      u 0 * (v 1 + v 2 + v 3) + u 1 * (v 0 + v 2 + v 3) +
        u 2 * (v 0 + v 1 + v 3) + u 3 * (v 0 + v 1 + v 2) = 0 := by
    intro u
    have h := hv u
    rw [secondDeriv_cubicQ1_apply, secondDeriv_cubicQ4_apply] at h
    have hp : (u 0 * v 1 + v 0 * u 1 + u 0 * v 3 + v 0 * u 3 + u 1 * v 2 + v 1 * u 2) +
        (u 0 * v 2 + v 0 * u 2 + u 1 * v 3 + v 1 * u 3 + u 2 * v 3 + v 2 * u 3) =
        u 0 * (v 1 + v 2 + v 3) + u 1 * (v 0 + v 2 + v 3) +
          u 2 * (v 0 + v 1 + v 3) + u 3 * (v 0 + v 1 + v 2) := by ring
    rw [hp] at h
    exact h
  have e0 := hlin (basis4 0)
  have e1 := hlin (basis4 1)
  have e2 := hlin (basis4 2)
  have e3 := hlin (basis4 3)
  simp only [basis4_0, basis4_1, basis4_2, basis4_3,
    zero_mul, one_mul, add_zero, zero_add] at e0 e1 e2 e3
  have hv_all : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
    generalize v 0 = a at e0 e1 e2 e3; generalize v 1 = b at e0 e1 e2 e3
    generalize v 2 = c at e0 e1 e2 e3; generalize v 3 = d at e0 e1 e2 e3
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact ⟨rfl, rfl, rfl, rfl⟩
      | exact absurd (And.intro (And.intro e0 e1) (And.intro e2 e3)) (by decide)
  ext i
  fin_cases i <;> simp [hv_all]

private lemma fin8_eq_of_blocks {u v : Fin 8 → ZMod 2}
    (hf : firstBlock (m := 4) (k := 4) u = firstBlock (m := 4) (k := 4) v)
    (hl : lastBlock (m := 4) (k := 4) u = lastBlock (m := 4) (k := 4) v) :
    u = v := by
  ext i
  refine Fin.addCases (m := 4) (n := 4) (fun j ↦ ?_) (fun j ↦ ?_) i
  · exact congrFun hf j
  · exact congrFun hl j

private lemma finrank_le_two_of_inj_pair
    {V : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (π : (Fin 8 → ZMod 2) → (ZMod 2 × ZMod 2))
    (hinj : ∀ v₁ ∈ V, ∀ v₂ ∈ V, π v₁ = π v₂ → v₁ = v₂) :
    Module.finrank (ZMod 2) V ≤ 2 := by
  classical
  set d := Module.finrank (ZMod 2) V
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] V :=
    LinearEquiv.ofFinrankEq (Fin d → ZMod 2) V (by simp [d])
  have hcardV : Fintype.card V = 2 ^ d := by
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hle : Fintype.card V ≤ Fintype.card (ZMod 2 × ZMod 2) := by
    refine Fintype.card_le_of_injective (fun v : V ↦ π v.1) fun v₁ v₂ hv ↦ ?_
    exact Subtype.ext (hinj v₁.1 v₁.2 v₂.1 v₂.2 hv)
  have hcard4 : Fintype.card (ZMod 2 × ZMod 2) = 2 ^ 2 := by decide
  rw [hcardV, hcard4] at hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

private lemma secondDeriv_pair_first {f g : (Fin 8 → ZMod 2) → ZMod 2}
    {qA₁ qB₁ qA₂ qB₂ : (Fin 4 → ZMod 2) → ZMod 2} {c₁ c₂ : ZMod 2}
    (hf : ∀ w : Fin 8 → ZMod 2,
      f w = qA₁ (firstBlock (m := 4) (k := 4) w) + qB₁ (lastBlock (m := 4) (k := 4) w) + c₁)
    (hg : ∀ w : Fin 8 → ZMod 2,
      g w = qA₂ (firstBlock (m := 4) (k := 4) w) + qB₂ (lastBlock (m := 4) (k := 4) w) + c₂)
    {v : Fin 8 → ZMod 2}
    (hsec : ∀ u : Fin 8 → ZMod 2, secondDeriv u v f 0 + secondDeriv u v g 0 = 0)
    (u₁ : Fin 4 → ZMod 2) :
    secondDeriv u₁ (firstBlock (m := 4) (k := 4) v) qA₁ 0 +
      secondDeriv u₁ (firstBlock (m := 4) (k := 4) v) qA₂ 0 = 0 := by
  let u : Fin (4 + 4) → ZMod 2 := Fin.addCases u₁ 0
  have h := hsec u
  rw [secondDeriv_cubicComp_eq qA₁ qB₁ c₁ hf, secondDeriv_cubicComp_eq qA₂ qB₂ c₂ hg] at h
  simp only [u, firstBlock_addCases, lastBlock_addCases, secondDeriv_zero_left, Pi.zero_apply,
    add_zero] at h
  exact h

private lemma secondDeriv_pair_last {f g : (Fin 8 → ZMod 2) → ZMod 2}
    {qA₁ qB₁ qA₂ qB₂ : (Fin 4 → ZMod 2) → ZMod 2} {c₁ c₂ : ZMod 2}
    (hf : ∀ w : Fin 8 → ZMod 2,
      f w = qA₁ (firstBlock (m := 4) (k := 4) w) + qB₁ (lastBlock (m := 4) (k := 4) w) + c₁)
    (hg : ∀ w : Fin 8 → ZMod 2,
      g w = qA₂ (firstBlock (m := 4) (k := 4) w) + qB₂ (lastBlock (m := 4) (k := 4) w) + c₂)
    {v : Fin 8 → ZMod 2}
    (hsec : ∀ u : Fin 8 → ZMod 2, secondDeriv u v f 0 + secondDeriv u v g 0 = 0)
    (u₂ : Fin 4 → ZMod 2) :
    secondDeriv u₂ (lastBlock (m := 4) (k := 4) v) qB₁ 0 +
      secondDeriv u₂ (lastBlock (m := 4) (k := 4) v) qB₂ 0 = 0 := by
  let u : Fin (4 + 4) → ZMod 2 := Fin.addCases 0 u₂
  have h := hsec u
  rw [secondDeriv_cubicComp_eq qA₁ qB₁ c₁ hf, secondDeriv_cubicComp_eq qA₂ qB₂ c₂ hg] at h
  simp only [u, firstBlock_addCases, lastBlock_addCases, secondDeriv_zero_left, Pi.zero_apply,
    zero_add] at h
  exact h

private lemma cubicComp1_eq_sum (w : Fin 8 → ZMod 2) :
    cubicComp1 w =
      cubicQ1 (firstBlock (m := 4) (k := 4) w) + cubicQ1 (lastBlock (m := 4) (k := 4) w) + 0 := by
  rw [cubicComp1_def, add_zero]

private lemma cubicComp2_eq_sum (w : Fin 8 → ZMod 2) :
    cubicComp2 w =
      cubicQ2 (firstBlock (m := 4) (k := 4) w) + cubicQ3 (lastBlock (m := 4) (k := 4) w) + 0 := by
  rw [cubicComp2_def, add_zero]

private lemma cubicComp3_eq_sum (w : Fin 8 → ZMod 2) :
    cubicComp3 w =
      cubicQ3 (firstBlock (m := 4) (k := 4) w) + cubicQ2 (lastBlock (m := 4) (k := 4) w) + 0 := by
  rw [cubicComp3_def, add_zero]

private lemma finrank_le_two_of_pair12
    {V : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 8 → ZMod 2}
    (h12 : ∀ v ∈ V, ∀ z, firstDeriv v cubicComp1 z + firstDeriv v cubicComp2 (z + a) = 0) :
    Module.finrank (ZMod 2) V ≤ 2 := by
  have hc2_const : ∀ u v z, secondDeriv u v cubicComp2 z = secondDeriv u v cubicComp2 0 :=
    secondDeriv_cubicComp_const cubicQ2 cubicQ3 0 cubicComp2_eq_sum
      secondDeriv_cubicQ2 secondDeriv_cubicQ3
  have hsec : ∀ v ∈ V, ∀ u, secondDeriv u v cubicComp1 0 + secondDeriv u v cubicComp2 0 = 0 :=
    fun v hv u ↦ secondDeriv_eq_zero_of_firstDeriv_add_shift h12 hc2_const hv u
  have hlast : ∀ v ∈ V, lastBlock (m := 4) (k := 4) v = 0 := fun v hv ↦
    ker_q1_q3_eq_zero (secondDeriv_pair_last cubicComp1_eq_sum cubicComp2_eq_sum (hsec v hv))
  have hfirst_coords : ∀ v ∈ V,
      firstBlock (m := 4) (k := 4) v 0 = 0 ∧
      firstBlock (m := 4) (k := 4) v 1 = firstBlock (m := 4) (k := 4) v 2 := fun v hv ↦
    ker_q1_q2_coords (secondDeriv_pair_first cubicComp1_eq_sum cubicComp2_eq_sum (hsec v hv))
  refine finrank_le_two_of_inj_pair
    (fun v ↦ (firstBlock (m := 4) (k := 4) v 1, firstBlock (m := 4) (k := 4) v 3)) ?_
  intro v₁ hv₁ v₂ hv₂ heq
  have hl := (hlast v₁ hv₁).trans (hlast v₂ hv₂).symm
  have hc₁ := hfirst_coords v₁ hv₁
  have hc₂ := hfirst_coords v₂ hv₂
  have hf : firstBlock (m := 4) (k := 4) v₁ = firstBlock (m := 4) (k := 4) v₂ := by
    ext i
    fin_cases i
    · exact hc₁.1.trans hc₂.1.symm
    · exact congrArg Prod.fst heq
    · exact hc₁.2.symm.trans ((congrArg Prod.fst heq).trans hc₂.2)
    · exact congrArg Prod.snd heq
  exact fin8_eq_of_blocks hf hl

private lemma finrank_le_two_of_pair13
    {V : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 8 → ZMod 2}
    (h13 : ∀ v ∈ V, ∀ z, firstDeriv v cubicComp1 z + firstDeriv v cubicComp3 (z + a) = 0) :
    Module.finrank (ZMod 2) V ≤ 2 := by
  have hc3_const : ∀ u v z, secondDeriv u v cubicComp3 z = secondDeriv u v cubicComp3 0 :=
    secondDeriv_cubicComp_const cubicQ3 cubicQ2 0 cubicComp3_eq_sum
      secondDeriv_cubicQ3 secondDeriv_cubicQ2
  have hsec : ∀ v ∈ V, ∀ u, secondDeriv u v cubicComp1 0 + secondDeriv u v cubicComp3 0 = 0 :=
    fun v hv u ↦ secondDeriv_eq_zero_of_firstDeriv_add_shift h13 hc3_const hv u
  have hfirst : ∀ v ∈ V, firstBlock (m := 4) (k := 4) v = 0 := fun v hv ↦
    ker_q1_q3_eq_zero (secondDeriv_pair_first cubicComp1_eq_sum cubicComp3_eq_sum (hsec v hv))
  have hlast_coords : ∀ v ∈ V,
      lastBlock (m := 4) (k := 4) v 0 = 0 ∧
      lastBlock (m := 4) (k := 4) v 1 = lastBlock (m := 4) (k := 4) v 2 := fun v hv ↦
    ker_q1_q2_coords (secondDeriv_pair_last cubicComp1_eq_sum cubicComp3_eq_sum (hsec v hv))
  refine finrank_le_two_of_inj_pair
    (fun v ↦ (lastBlock (m := 4) (k := 4) v 1, lastBlock (m := 4) (k := 4) v 3)) ?_
  intro v₁ hv₁ v₂ hv₂ heq
  have hf := (hfirst v₁ hv₁).trans (hfirst v₂ hv₂).symm
  have hc₁ := hlast_coords v₁ hv₁
  have hc₂ := hlast_coords v₂ hv₂
  have hl : lastBlock (m := 4) (k := 4) v₁ = lastBlock (m := 4) (k := 4) v₂ := by
    ext i
    fin_cases i
    · exact hc₁.1.trans hc₂.1.symm
    · exact congrArg Prod.fst heq
    · exact hc₁.2.symm.trans ((congrArg Prod.fst heq).trans hc₂.2)
    · exact congrArg Prod.snd heq
  exact fin8_eq_of_blocks hf hl

private lemma eq_bot_of_pair14
    {V : Submodule (ZMod 2) (Fin 8 → ZMod 2)} {a : Fin 8 → ZMod 2}
    (h14 : ∀ v ∈ V, ∀ z, firstDeriv v cubicComp1 z + firstDeriv v cubicComp4 (z + a) = 0) :
    V = ⊥ := by
  have hc4_const : ∀ u v z, secondDeriv u v cubicComp4 z = secondDeriv u v cubicComp4 0 :=
    secondDeriv_cubicComp_const cubicQ4 cubicQ4 1 cubicComp4_def
      secondDeriv_cubicQ4 secondDeriv_cubicQ4
  have hsec : ∀ v ∈ V, ∀ u, secondDeriv u v cubicComp1 0 + secondDeriv u v cubicComp4 0 = 0 :=
    fun v hv u ↦ secondDeriv_eq_zero_of_firstDeriv_add_shift h14 hc4_const hv u
  rw [eq_bot_iff]
  intro v hv
  exact fin8_eq_of_blocks
    (ker_q1_q4_eq_zero (secondDeriv_pair_first cubicComp1_eq_sum cubicComp4_def (hsec v hv)))
    (ker_q1_q4_eq_zero (secondDeriv_pair_last cubicComp1_eq_sum cubicComp4_def (hsec v hv)))

/-- The explicit $10$-variable cubic bent function `cubicBent10` lies outside the completed
Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem not_inCompletedMM_cubicBent10 : ¬ InCompletedMM cubicBent10 := by
  have hb := isBent_cubicBent10
  rw [cubicBent10_def] at hb ⊢
  rw [not_inCompletedMM_concat4_iff_of_isBent (by decide : 2 ≤ 8) hb isBent_cubicComp1]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, a, _, _, _, _, hVdim, h12 | h13 | h14⟩
    · have hle := finrank_le_two_of_pair12 fun v hv z ↦ (h12 v hv z).1
      omega
    · have hle := finrank_le_two_of_pair13 fun v hv z ↦ (h13 v hv z).1
      omega
    · have hbot := eq_bot_of_pair14 fun v hv z ↦ (h14 v hv z).1
      rw [hbot, finrank_bot] at hVdim
      omega
  · rintro ⟨V, a, b, _, _, _, _, hVdim, hderiv, _⟩
    have hle := finrank_le_two_of_pair13 fun v hv z ↦ (hderiv v hv z).1
    omega

end CubicBent10

/-! ### Existence of Cubic Bent Functions Outside $\mathcal{M}^\#$ for Even $n \ge 10$ -/

section CubicBentAllEven

private lemma isMultilinearPoly_rename_of_injective {m k : ℕ}
    {f : Fin m → Fin k} (hf : Function.Injective f)
    {p : MvPolynomial (Fin m) (ZMod 2)} (hp : BooleanFunction.IsMultilinearPoly p) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.rename f p) := by
  classical
  rw [BooleanFunction.isMultilinearPoly_iff]
  intro d hd j
  rw [MvPolynomial.support_rename_of_injective hf, Finset.mem_image] at hd
  rcases hd with ⟨d', hd', rfl⟩
  by_cases hj : ∃ i : Fin m, f i = j
  · rcases hj with ⟨i, rfl⟩
    rw [Finsupp.mapDomain_apply_of_injective hf d' i]
    exact hp d' hd' i
  · rw [Finsupp.mapDomain_of_notMem_range d' j hj]
    omega

private lemma totalDegree_rename_of_injective {m k : ℕ}
    {f : Fin m → Fin k} (hf : Function.Injective f) (p : MvPolynomial (Fin m) (ZMod 2)) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree := by
  classical
  apply le_antisymm
  · exact MvPolynomial.totalDegree_rename_le f p
  · by_cases hp0 : p = 0
    · simp [hp0]
    · obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup p.support
        (MvPolynomial.support_nonempty.mpr hp0) (fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e)
      have hdeg : p.totalDegree = d.sum fun _ e ↦ e := hsup
      have hcoeff : (MvPolynomial.rename f p).coeff (Finsupp.mapDomain f d) = p.coeff d :=
        MvPolynomial.coeff_rename_mapDomain f hf p d
      have hd_mem : Finsupp.mapDomain f d ∈ (MvPolynomial.rename f p).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact MvPolynomial.mem_support_iff.mp hd
      have hsum : (Finsupp.mapDomain f d).sum (fun _ e ↦ e) = d.sum fun _ e ↦ e :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [hdeg, ← hsum]
      exact MvPolynomial.le_totalDegree hd_mem

private lemma isMultilinearPoly_X_mul_X {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin m) (ZMod 2)) := by
  classical
  rw [BooleanFunction.isMultilinearPoly_iff]
  intro d hd i
  have hmono : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin m) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmono] at hd
  have hd_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst hd_eq
  rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases hia : a = i <;> by_cases hib : b = i
  · exact absurd (hia.trans hib.symm) hab
  · simp [hia, hib]
  · simp [hia, hib]
  · simp [hia, hib]

private lemma isMultilinearPoly_add_local {m : ℕ} {p q : MvPolynomial (Fin m) (ZMod 2)}
    (hp : BooleanFunction.IsMultilinearPoly p) (hq : BooleanFunction.IsMultilinearPoly q) :
    BooleanFunction.IsMultilinearPoly (p + q) := by
  classical
  rw [BooleanFunction.isMultilinearPoly_iff]
  intro d hd i
  exact (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim
    (fun h ↦ hp d h i) (fun h ↦ hq d h i)

/-- Adjoining a quadratic tail via `korsakovaF g 0` preserves the algebraic degree whenever
$2 < \mathrm{algDeg}(g)$. -/
theorem algDeg_korsakovaF_zero_eq {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2}
    (hg : 2 < algDeg g) :
    algDeg (korsakovaF g 0) = algDeg g := by
  classical
  let p := BooleanFunction.anfPoly g
  let a : Fin (n + 2) := Fin.castSucc (Fin.last n)
  let b : Fin (n + 2) := Fin.last (n + 1)
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    simp [a, b] at hval
  let p₁ : MvPolynomial (Fin (n + 2)) (ZMod 2) := MvPolynomial.rename (Fin.castAdd 2) p
  let p₂ : MvPolynomial (Fin (n + 2)) (ZMod 2) := MvPolynomial.X a * MvPolynomial.X b
  let q : MvPolynomial (Fin (n + 2)) (ZMod 2) := p₁ + p₂
  have hcast_inj : Function.Injective (Fin.castAdd 2 : Fin n → Fin (n + 2)) := by
    intro i j hij
    exact Fin.ext (by simpa using congrArg Fin.val hij)
  have hp_ml : BooleanFunction.IsMultilinearPoly p := BooleanFunction.isMultilinearPoly_anfPoly g
  have hq_ml : BooleanFunction.IsMultilinearPoly q :=
    isMultilinearPoly_add_local (isMultilinearPoly_rename_of_injective hcast_inj hp_ml)
      (isMultilinearPoly_X_mul_X hab)
  have hq_eval : ∀ w : Fin (n + 2) → ZMod 2, MvPolynomial.eval w q = korsakovaF g 0 w := by
    intro w
    have hcomp : w ∘ Fin.castAdd 2 = Fin.init (Fin.init w) := by
      ext i
      rfl
    have hzero : dotProduct (0 : Fin n → ZMod 2) (Fin.init (Fin.init w)) = 0 := zero_dotProduct _
    simp only [q, p₁, p₂, map_add, MvPolynomial.eval_rename, hcomp, map_mul, MvPolynomial.eval_X,
      korsakovaF_def, a, b, hzero, mul_zero, add_zero]
    rw [BooleanFunction.eval_anfPoly]
  have hp₁_deg : p₁.totalDegree = algDeg g := by
    rw [totalDegree_rename_of_injective hcast_inj p, algDeg_def]
  have hp₂_deg : p₂.totalDegree ≤ 2 := by
    have hX : ∀ c : Fin (n + 2),
        (MvPolynomial.X c : MvPolynomial (Fin (n + 2)) (ZMod 2)).totalDegree ≤ 1 := fun c ↦ by
      rw [MvPolynomial.X]
      exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hX a) (hX b))
  have hq_deg : q.totalDegree = algDeg g := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add p₁ p₂).trans ?_
      rw [hp₁_deg]
      omega
    · have hp₁_ne : p₁ ≠ 0 := by
        intro h0
        rw [h0, MvPolynomial.totalDegree_zero] at hp₁_deg
        omega
      obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup p₁.support
        (MvPolynomial.support_nonempty.mpr hp₁_ne)
        (fun s : Fin (n + 2) →₀ ℕ ↦ s.sum fun _ e ↦ e)
      have hds : d.sum (fun _ e ↦ e) = algDeg g := hsup.symm.trans hp₁_deg
      have hd_not2 : d ∉ p₂.support := by
        intro hd2
        have hle := (MvPolynomial.le_totalDegree hd2).trans hp₂_deg
        omega
      have hc2 : p₂.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd_not2
      have hcq : q.coeff d = p₁.coeff d := by
        simp [q, hc2]
      have hdq : d ∈ q.support := by
        rw [MvPolynomial.mem_support_iff, hcq]
        exact MvPolynomial.mem_support_iff.mp hd
      rw [← hds]
      exact MvPolynomial.le_totalDegree hdq
  rw [show korsakovaF g 0 = fun w ↦ MvPolynomial.eval w q from
      funext fun w ↦ (hq_eval w).symm,
    algDeg_eq_of_isMultilinearPoly hq_ml, hq_deg]

private lemma exists_cubic_isBent_outside_MM_step (k : ℕ) :
    ∃ f : (Fin (10 + 2 * k) → ZMod 2) → ZMod 2,
      IsBent f ∧ algDeg f = 3 ∧ ¬ InCompletedMM f := by
  induction k with
  | zero =>
    exact ⟨cubicBent10, isBent_cubicBent10, algDeg_cubicBent10, not_inCompletedMM_cubicBent10⟩
  | succ k ih =>
    rcases ih with ⟨g, hg_bent, hg_deg, hg_out⟩
    refine ⟨korsakovaF g 0, isBent_korsakova hg_bent 0, ?_, ?_⟩
    · have hgt : 2 < algDeg g := by omega
      rw [algDeg_korsakovaF_zero_eq hgt, hg_deg]
    · exact (inCompletedMM_korsakova_iff g 0).not.mpr hg_out

/-- For every even integer $n \ge 10$, there exists a cubic bent Boolean function
$f : \mathbb{F}_2^n \to \mathbb{F}_2$ outside the completed Maiorana–McFarland class
$\mathcal{M}^\#$. -/
theorem exists_cubic_isBent_outside_MM {n : ℕ} (hn_even : Even n) (hn10 : 10 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → ZMod 2, IsBent f ∧ algDeg f = 3 ∧ ¬ InCompletedMM f := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 10 + 2 * k = n := by
    refine ⟨(n - 10) / 2, ?_⟩
    rcases hn_even with ⟨m, rfl⟩
    omega
  subst hk
  exact exists_cubic_isBent_outside_MM_step k

/-- Non-vacuity witness instantiating `not_inCompletedMM_concat4_ghg_succ_of_not_inCompletedMM`
on $g = h = \mathrm{cubicBent10}$, yielding a $12$-variable bent function outside
$\mathcal{M}^\#$. -/
theorem designGH_cubicBent10_witness :
    IsBent (concat4 cubicBent10 cubicBent10 cubicBent10 (fun x ↦ cubicBent10 x + 1)) ∧
      ¬ InCompletedMM
        (concat4 cubicBent10 cubicBent10 cubicBent10 (fun x ↦ cubicBent10 x + 1)) :=
  not_inCompletedMM_concat4_ghg_succ_of_not_inCompletedMM
    isBent_cubicBent10 not_inCompletedMM_cubicBent10 isBent_cubicBent10

end CubicBentAllEven

end Papers.arxiv_2404_16220
