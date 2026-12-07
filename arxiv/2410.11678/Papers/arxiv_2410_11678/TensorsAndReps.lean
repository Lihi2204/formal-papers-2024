module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v3), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Spatial Rotation Representations, Symmetric Tensors, and Traceless Harmonics

This module formalizes the representation-theoretic and tensor-algebraic foundations of Section 1.1
of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v3`).

## Main declarations

* `Papers.arxiv_2410_11678.Space` and `Papers.arxiv_2410_11678.SO`: $d$-dimensional flat
  Euclidean space $\mathbb{R}^d$ and its special orthogonal group $\mathrm{SO}(d)$.
* `Papers.arxiv_2410_11678.trivialRep`, `definingRep`, `symPowerRep`, `extPowerRep`: the
  singlet $\mathbf{1}$, defining vector representation $\square$, symmetric power
  $\square^{\odot k}$, and exterior power $\square^{\wedge k}$ of $\mathrm{SO}(d)$.
* `Papers.arxiv_2410_11678.symTensor`, `altTensor`, `tracelessSymTensor`: totally symmetric,
  totally antisymmetric, and totally traceless totally symmetric $k$-tensors ($\square^{\vee k}$),
  together with the rank-2 and rank-3 symmetrization, antisymmetrization, and traceless
  symmetrization projectors (`eqs. (3a)–(3f)`).
* `Papers.arxiv_2410_11678.tensorToPoly` and `polyToSymTensor`: polynomial-tensor bridge
  connecting symmetric tensors to homogeneous polynomials and harmonic polynomials
  (`MvPolynomial.harmonicSubmodule (Fin d) ℝ k`).

## Source correspondence

* Section 1.1 (`forme-frattoniche2.tex`, lines 84–99): symmetrization $(\dotso)$,
  antisymmetrization $[\dotso]$, traceless symmetrization $\langle\dotso\rangle$, and
  $\mathrm{SO}(d)$ representations $\mathbf{1}$, $\square$, $\square^{\odot k}$,
  $\square^{\wedge k}$, and $\square^{\vee k}$.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Special orthogonal group $\mathrm{SO}(d)$ and fundamental representations -/

/-- Flat $d$-dimensional Euclidean spatial vector space $\mathbb{R}^d$. -/
abbrev Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The special orthogonal group $\mathrm{SO}(d)$ of flat $d$-dimensional Euclidean
space. -/
abbrev SO (d : ℕ) : Type := TauCeti.specialOrthogonalGroup (Space d)

/-- The trivial (singlet) $1$-dimensional representation $\mathbf{1}$ of $\mathrm{SO}(d)$. -/
noncomputable def trivialRep (d : ℕ) : Representation ℝ (SO d) ℝ :=
  Representation.trivial ℝ (SO d) ℝ

/-- The defining $d$-dimensional vector representation $\square$ of $\mathrm{SO}(d)$
acting on $\mathbb{R}^d$. -/
@[expose] noncomputable def definingRep (d : ℕ) : Representation ℝ (SO d) (Space d) where
  toFun g := (g.1 : Space d →L[ℝ] Space d).toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g₁ g₂ := by
    ext x
    simp

@[simp]
theorem definingRep_apply (d : ℕ) (g : SO d) (x : Space d) :
    definingRep d g x = (g.1 : Space d →L[ℝ] Space d) x := by
  unfold definingRep; rfl

/-- The $k$-th symmetric tensor power representation $\square^{\odot k}$ of
$\mathrm{SO}(d)$. -/
noncomputable def symPowerRep (d k : ℕ) : Representation ℝ (SO d) (Sym[ℝ]^k (Space d)) :=
  (definingRep d).symmetricPower k

/-- The $k$-th exterior (totally antisymmetric) power representation $\square^{\wedge k}$ of
$\mathrm{SO}(d)$. -/
noncomputable def extPowerRep (d k : ℕ) : Representation ℝ (SO d) (⋀[ℝ]^k (Space d)) :=
  (definingRep d).exteriorPower k

/-! ### 2. Coordinate tensors, symmetrization, antisymmetrization, and traceless tensors -/

/-- Rank-$k$ covariant/contravariant coordinate tensors on $\mathbb{R}^d$. -/
abbrev Tensor (d k : ℕ) : Type := (Fin k → Fin d) → ℝ

/-- Totally symmetric rank-$k$ tensors on $\mathbb{R}^d$. -/
@[expose] def symTensor (d k : ℕ) : Submodule ℝ (Tensor d k) where
  carrier := {T | ∀ σ : Equiv.Perm (Fin k), ∀ idx, T (idx ∘ σ) = T idx}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ σ idx := by simp [h₁ σ idx, h₂ σ idx]
  smul_mem' c _ h σ idx := by simp [h σ idx]

@[simp]
theorem mem_symTensor_iff {d k : ℕ} {T : Tensor d k} :
    T ∈ symTensor d k ↔ ∀ σ : Equiv.Perm (Fin k), ∀ idx, T (idx ∘ σ) = T idx :=
  Iff.rfl

/-- Totally antisymmetric rank-$k$ tensors on $\mathbb{R}^d$. -/
@[expose] def altTensor (d k : ℕ) : Submodule ℝ (Tensor d k) where
  carrier :=
    {T | ∀ σ : Equiv.Perm (Fin k), ∀ idx,
      T (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * T idx}
  zero_mem' _ _ := by simp
  add_mem' h₁ h₂ σ idx := by simp [h₁ σ idx, h₂ σ idx, mul_add]
  smul_mem' c _ h σ idx := by simp [h σ idx]; ring

@[simp]
theorem mem_altTensor_iff {d k : ℕ} {T : Tensor d k} :
    T ∈ altTensor d k ↔
      ∀ σ : Equiv.Perm (Fin k), ∀ idx,
        T (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * T idx :=
  Iff.rfl

/-- Normalized total symmetrization $X^{(i_1 \dots i_k)} = \frac{1}{k!} \sum_{\sigma \in S_k}
X_{i_{\sigma(1)} \dots i_{\sigma(k)}}$ on rank-$k$ tensors. -/
noncomputable def symmetrize {d k : ℕ} : Tensor d k →ₗ[ℝ] Tensor d k where
  toFun T idx := ((Nat.factorial k : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ)
  map_add' T₁ T₂ := by
    ext idx
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c T := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext σ
    ring

theorem symmetrize_apply {d k : ℕ} (T : Tensor d k) (idx : Fin k → Fin d) :
    symmetrize T idx = ((Nat.factorial k : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) := by
  unfold symmetrize; rfl

/-- `symmetrize T` is always totally symmetric. -/
theorem symmetrize_mem_symTensor {d k : ℕ} (T : Tensor d k) :
    symmetrize T ∈ symTensor d k := by
  intro τ idx
  simp only [symmetrize_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  rfl

/-- On an already symmetric tensor, `symmetrize` acts as the identity. -/
theorem symmetrize_eq_self {d k : ℕ} {T : Tensor d k} (hT : T ∈ symTensor d k) :
    symmetrize T = T := by
  ext idx
  simp only [symmetrize_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) = (Nat.factorial k : ℝ) * T idx := by
    simp_rw [hT _ idx]
    simp [Fintype.card_perm]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [hsum, inv_mul_cancel_left₀ hfac]

/-- Rank-2 normalized symmetrization matches $X^{(ij)} = \frac{1}{2}(X^{ij} + X^{ji})$
(`eq. (3a)`). -/
theorem symmetrize_rank2 (d : ℕ) (T : Tensor d 2) (i j : Fin d) :
    symmetrize T ![i, j] = (1 / 2 : ℝ) * (T ![i, j] + T ![j, i]) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have h1 : (![i, j] ∘ (1 : Equiv.Perm (Fin 2))) = ![i, j] := rfl
  have h2 : (![i, j] ∘ Equiv.swap (0 : Fin 2) 1) = ![j, i] := by
    ext a; fin_cases a <;> rfl
  calc
    symmetrize T ![i, j] =
        ((Nat.factorial 2 : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin 2), T (![i, j] ∘ σ) := rfl
    _ = (1 / 2 : ℝ) * (T ![i, j] + T ![j, i]) := by
      rw [huniv, Finset.sum_pair hne, h1, h2]
      norm_num

/-- Normalized total antisymmetrization $X^{[i_1 \dots i_k]} = \frac{1}{k!} \sum_{\sigma \in S_k}
\mathrm{sgn}(\sigma) X_{i_{\sigma(1)} \dots i_{\sigma(k)}}$ on rank-$k$ tensors. -/
noncomputable def antisymmetrize {d k : ℕ} : Tensor d k →ₗ[ℝ] Tensor d k where
  toFun T idx :=
    ((Nat.factorial k : ℝ))⁻¹ *
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (idx ∘ σ)
  map_add' T₁ T₂ := by
    ext idx
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    ext idx
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1
    ext σ
    ring

theorem antisymmetrize_apply {d k : ℕ} (T : Tensor d k) (idx : Fin k → Fin d) :
    antisymmetrize T idx =
      ((Nat.factorial k : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (idx ∘ σ) := by
  unfold antisymmetrize; rfl

/-- `antisymmetrize T` is always totally antisymmetric. -/
theorem antisymmetrize_mem_altTensor {d k : ℕ} (T : Tensor d k) :
    antisymmetrize T ∈ altTensor d k := by
  intro τ idx
  simp only [antisymmetrize_apply]
  have hcomm :
      ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          (((Nat.factorial k : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (idx ∘ σ)) =
        ((Nat.factorial k : ℝ))⁻¹ *
          ∑ σ : Equiv.Perm (Fin k),
            (((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) * T (idx ∘ σ) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hcomm]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  have hsign :
      ((Equiv.Perm.sign ((Equiv.mulLeft τ) σ) : ℤ) : ℝ) =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    change ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) = _
    rw [map_mul, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
    have h1 : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rw [← sq]
      exact congrArg Units.val (Int.units_sq (Equiv.Perm.sign τ))
    exact_mod_cast h1
  rw [hsign, ← mul_assoc, hsq, one_mul]
  rfl

/-- Unnormalized rank-2 antisymmetrization $X^{[ij]} = X^{ij} - X^{ji}$ (`eq. (3b)`). -/
def antisymmetrize2 (d : ℕ) : Tensor d 2 →ₗ[ℝ] Tensor d 2 where
  toFun T idx := T idx - T (idx ∘ Equiv.swap 0 1)
  map_add' T₁ T₂ := by ext idx; simp; ring
  map_smul' c T := by ext idx; simp; ring

theorem antisymmetrize2_apply (d : ℕ) (T : Tensor d 2) (i j : Fin d) :
    antisymmetrize2 d T ![i, j] = T ![i, j] - T ![j, i] := by
  have h2 : (![i, j] ∘ Equiv.swap (0 : Fin 2) 1) = ![j, i] := by
    ext a; fin_cases a <;> rfl
  simp [antisymmetrize2, h2]

/-- Metric trace contraction $\mathrm{tr}(T)_{i_1 \dots i_k} =
\sum_{a} T_{a, a, i_1, \dots, i_k}$ with respect to the Euclidean Kronecker delta $\delta_{ab}$. -/
@[expose] def traceContract {d k : ℕ} : Tensor d (k + 2) →ₗ[ℝ] Tensor d k where
  toFun T idx := ∑ a : Fin d, T (Fin.cons a (Fin.cons a idx))
  map_add' T₁ T₂ := by ext idx; simp [Finset.sum_add_distrib]
  map_smul' c T := by ext idx; simp [Finset.mul_sum]

theorem traceContract_apply {d k : ℕ} (T : Tensor d (k + 2)) (idx : Fin k → Fin d) :
    traceContract T idx = ∑ a : Fin d, T (Fin.cons a (Fin.cons a idx)) := by
  unfold traceContract; rfl

/-- Totally symmetric, totally traceless rank-$k$ tensors $\square^{\vee k}$ on $\mathbb{R}^d$.
For $k \le 1$ every symmetric tensor is traceless; for $k = m + 2$, `traceContract T = 0`. -/
@[expose] def tracelessSymTensor (d : ℕ) : (k : ℕ) → Submodule ℝ (Tensor d k)
  | 0 => symTensor d 0
  | 1 => symTensor d 1
  | m + 2 => symTensor d (m + 2) ⊓ LinearMap.ker (traceContract (d := d) (k := m))

theorem tracelessSymTensor_le_symTensor (d : ℕ) :
    ∀ k : ℕ, tracelessSymTensor d k ≤ symTensor d k
  | 0 => le_rfl
  | 1 => le_rfl
  | _ + 2 => inf_le_left

@[simp]
theorem mem_tracelessSymTensor_add_two_iff {d m : ℕ} {T : Tensor d (m + 2)} :
    T ∈ tracelessSymTensor d (m + 2) ↔ T ∈ symTensor d (m + 2) ∧ traceContract T = 0 :=
  Iff.rfl

/-- Rank-2 traceless symmetric projection $X^{\langle ij \rangle} = X^{(ij)} -
\frac{1}{d} X^{kl}\delta_{kl}\delta^{ij}$ (`eq. (3c)`). -/
noncomputable def tracelessSym2 (d : ℕ) : Tensor d 2 →ₗ[ℝ] Tensor d 2 where
  toFun T idx :=
    symmetrize T idx -
      (if idx 0 = idx 1 then ((d : ℝ))⁻¹ * ∑ a : Fin d, T ![a, a] else 0)
  map_add' T₁ T₂ := by
    ext idx
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c T := by
    ext idx
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · have hsum : ∑ a : Fin d, c * T ![a, a] = c * ∑ a : Fin d, T ![a, a] := by
        rw [← Finset.mul_sum]
      rw [hsum]
      ring
    · ring

theorem tracelessSym2_apply (d : ℕ) (T : Tensor d 2) (i j : Fin d) :
    tracelessSym2 d T ![i, j] =
      symmetrize T ![i, j] - (if i = j then ((d : ℝ))⁻¹ * ∑ a : Fin d, T ![a, a] else 0) := by
  unfold tracelessSym2; rfl

/-- For $d \ge 1$, `tracelessSym2 d T` is symmetric and traceless (`tracelessSymTensor d 2`). -/
theorem tracelessSym2_mem {d : ℕ} [NeZero d] (T : Tensor d 2) :
    tracelessSym2 d T ∈ tracelessSymTensor d 2 := by
  rw [mem_tracelessSymTensor_add_two_iff]
  refine ⟨?_, ?_⟩
  · intro σ idx
    have hsym := symmetrize_mem_symTensor T σ idx
    have heq : (idx ∘ σ) 0 = (idx ∘ σ) 1 ↔ idx 0 = idx 1 := by
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
        have huniv : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
          have hall : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
            decide
          rw [← hall]
          exact Finset.mem_univ σ
        simpa using huniv
      rcases hσ with rfl | rfl <;> simp [eq_comm]
    simp only [tracelessSym2, LinearMap.coe_mk, AddHom.coe_mk, hsym, heq]
  · ext idx
    have hidx : idx = Fin.elim0 := Subsingleton.elim _ _
    subst hidx
    simp only [traceContract_apply, Pi.zero_apply]
    have hcons : ∀ a : Fin d, (Fin.cons a (Fin.cons a Fin.elim0) : Fin 2 → Fin d) = ![a, a] := by
      intro a; ext r; fin_cases r <;> rfl
    simp_rw [hcons, tracelessSym2_apply, symmetrize_rank2]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
    simp only [↓reduceIte, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ i : Fin d, (T ![i, i] + T ![i, i]) = 2 * ∑ a : Fin d, T ![a, a] := by
      rw [Finset.sum_add_distrib, two_mul]
    rw [h2, ← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      ← mul_assoc, inv_mul_cancel₀ hd, one_mul, sub_self]

/-- Rank-3 traceless symmetric projection $X^{\langle ijk \rangle} = X^{(ijk)} -
\frac{\delta_{lm}}{d+2}(\delta^{ij} X^{(klm)} + \delta^{jk} X^{(ilm)} + \delta^{ki} X^{(jlm)})$
(`eq. (3f)`). -/
noncomputable def tracelessSym3 (d : ℕ) : Tensor d 3 →ₗ[ℝ] Tensor d 3 where
  toFun T idx :=
    symmetrize T idx -
      (((d : ℝ) + 2)⁻¹ *
        ((if idx 0 = idx 1 then ∑ l : Fin d, symmetrize T ![idx 2, l, l] else 0) +
         (if idx 1 = idx 2 then ∑ l : Fin d, symmetrize T ![idx 0, l, l] else 0) +
         (if idx 2 = idx 0 then ∑ l : Fin d, symmetrize T ![idx 1, l, l] else 0)))
  map_add' T₁ T₂ := by
    ext idx
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' c T := by
    ext idx
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hs : ∀ u : Fin d,
        ∑ l : Fin d, c * symmetrize T ![u, l, l] = c * ∑ l : Fin d, symmetrize T ![u, l, l] := by
      intro u; rw [← Finset.mul_sum]
    simp_rw [hs]
    split_ifs <;> ring

theorem tracelessSym3_apply (d : ℕ) (T : Tensor d 3) (i j k : Fin d) :
    tracelessSym3 d T ![i, j, k] =
      symmetrize T ![i, j, k] -
        (((d : ℝ) + 2)⁻¹ *
          ((if i = j then ∑ l : Fin d, symmetrize T ![k, l, l] else 0) +
           (if j = k then ∑ l : Fin d, symmetrize T ![i, l, l] else 0) +
           (if k = i then ∑ l : Fin d, symmetrize T ![j, l, l] else 0))) := by
  unfold tracelessSym3; rfl

private lemma sum_ite_eq_val {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ a : Fin d, (if a = j then f a else 0) = f j := by
  simp

private lemma sum_ite_eq_val' {d : ℕ} (j : Fin d) (f : Fin d → ℝ) :
    ∑ a : Fin d, (if j = a then f a else 0) = f j := by
  simp

/-- `tracelessSym3 d T` is totally symmetric and totally traceless (`tracelessSymTensor d 3`). -/
theorem tracelessSym3_mem (d : ℕ) (T : Tensor d 3) :
    tracelessSym3 d T ∈ tracelessSymTensor d 3 := by
  rw [mem_tracelessSymTensor_add_two_iff]
  refine ⟨?_, ?_⟩
  · intro σ idx
    have hsym := symmetrize_mem_symTensor T σ idx
    simp only [tracelessSym3, LinearMap.coe_mk, AddHom.coe_mk, hsym]
    congr 2
    have hcases : ∀ a b c : Fin 3,
        a ≠ b → b ≠ c → c ≠ a →
        ((if idx a = idx b then ∑ l : Fin d, symmetrize T ![idx c, l, l] else 0) +
         (if idx b = idx c then ∑ l : Fin d, symmetrize T ![idx a, l, l] else 0) +
         (if idx c = idx a then ∑ l : Fin d, symmetrize T ![idx b, l, l] else 0)) =
        ((if idx 0 = idx 1 then ∑ l : Fin d, symmetrize T ![idx 2, l, l] else 0) +
         (if idx 1 = idx 2 then ∑ l : Fin d, symmetrize T ![idx 0, l, l] else 0) +
         (if idx 2 = idx 0 then ∑ l : Fin d, symmetrize T ![idx 1, l, l] else 0)) := by
      have hflip : ∀ u v : Fin d, ∀ w : ℝ,
          (if u = v then w else 0) = (if v = u then w else 0) := by
        intro u v w
        by_cases h : u = v
        · subst h; rfl
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      have h0 : (0 : Fin 3) = ⟨0, by decide⟩ := rfl
      have h1 : (1 : Fin 3) = ⟨1, by decide⟩ := rfl
      have h2 : (2 : Fin 3) = ⟨2, by decide⟩ := rfl
      intro a b c hab hbc hca
      rw [h0, h1, h2]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hbc
        | exact absurd rfl hca
        | (try rw [hflip (idx ⟨1, _⟩) (idx ⟨0, _⟩)])
          (try rw [hflip (idx ⟨2, _⟩) (idx ⟨1, _⟩)])
          (try rw [hflip (idx ⟨0, _⟩) (idx ⟨2, _⟩)])
          ring
    exact hcases (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · ext idx
    have hidx : idx = ![idx 0] := by ext r; fin_cases r; rfl
    rw [hidx]
    simp only [traceContract_apply, Pi.zero_apply]
    have hcons :
        ∀ a : Fin d, (Fin.cons a (Fin.cons a ![idx 0]) : Fin 3 → Fin d) = ![a, a, idx 0] := by
      intro a; ext r; fin_cases r <;> rfl
    simp_rw [hcons]
    have hsym_perm : ∀ a l : Fin d, symmetrize T ![a, l, l] = symmetrize T ![l, l, a] := by
      intro a l
      have h := symmetrize_mem_symTensor T (Equiv.swap 0 2) ![l, l, a]
      have heq : (![l, l, a] ∘ Equiv.swap (0 : Fin 3) 2) = ![a, l, l] := by
        ext r; fin_cases r <;> rfl
      rwa [heq] at h
    set S0 : ℝ := ∑ a : Fin d, symmetrize T ![a, a, idx 0]
    set G : Fin d → ℝ := fun a ↦ ∑ l : Fin d, symmetrize T ![a, l, l]
    have hG0 : G (idx 0) = S0 :=
      Finset.sum_congr rfl fun a _ ↦ hsym_perm (idx 0) a
    have hterm : ∀ a : Fin d,
        tracelessSym3 d T ![a, a, idx 0] =
          symmetrize T ![a, a, idx 0] -
            ((d : ℝ) + 2)⁻¹ *
              (G (idx 0) + (if a = idx 0 then G (idx 0) else 0) +
               (if idx 0 = a then G (idx 0) else 0)) := by
      intro a
      rw [tracelessSym3_apply, ite_eq_left rfl]
      have ha1 : (if a = idx 0 then G a else 0) = (if a = idx 0 then G (idx 0) else 0) := by
        split_ifs with h <;> simp [h]
      have ha2 : (if idx 0 = a then G a else 0) = (if idx 0 = a then G (idx 0) else 0) := by
        split_ifs with h <;> simp [h]
      change symmetrize T ![a, a, idx 0] -
        ((d : ℝ) + 2)⁻¹ *
          (G (idx 0) + (if a = idx 0 then G a else 0) + (if idx 0 = a then G a else 0)) = _
      rw [ha1, ha2]
    have hd2 : ((d : ℝ) + 2) ≠ 0 := by positivity
    calc
      (∑ a : Fin d, tracelessSym3 d T ![a, a, idx 0]) =
          ∑ a : Fin d,
            (symmetrize T ![a, a, idx 0] -
              ((d : ℝ) + 2)⁻¹ *
                (G (idx 0) + (if a = idx 0 then G (idx 0) else 0) +
                 (if idx 0 = a then G (idx 0) else 0))) :=
        Finset.sum_congr rfl fun a _ ↦ hterm a
      _ = S0 - ((d : ℝ) + 2)⁻¹ * ((d : ℝ) * S0 + S0 + S0) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sum_ite_eq_val (idx 0) (fun _ ↦ G (idx 0)),
          sum_ite_eq_val' (idx 0) (fun _ ↦ G (idx 0)), hG0]
      _ = 0 := by
        field_simp [hd2]
        ring

private lemma finset_univ_perm_three :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
       Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
  decide

private lemma sum_perm_three (f : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1 * Equiv.swap 1 2) +
        f (Equiv.swap 0 1) + f (Equiv.swap 1 2 * Equiv.swap 0 1) + f (Equiv.swap 0 2) := by
  rw [finset_univ_perm_three]
  simp only [Finset.mem_insert, Finset.mem_singleton, show ¬((1 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 ∨ (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 ∨
      (1 : Equiv.Perm (Fin 3)) = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 2) by decide,
    show ¬(Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 1 ∨
      Equiv.swap (1 : Fin 3) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      Equiv.swap (1 : Fin 3) 2 = Equiv.swap 0 2) by decide,
    show ¬(Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 1 ∨
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = Equiv.swap 0 2) by decide,
    show ¬(Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
      Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 2) by decide,
    show ¬(Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = Equiv.swap 0 2) by decide,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Rank-3 normalized symmetrization (`eq. (3d)`). -/
theorem symmetrize_rank3 (d : ℕ) (T : Tensor d 3) (i j k : Fin d) :
    symmetrize T ![i, j, k] =
      (1 / 6 : ℝ) *
        (T ![i, j, k] + T ![i, k, j] + T ![j, k, i] +
         T ![j, i, k] + T ![k, i, j] + T ![k, j, i]) := by
  simp only [symmetrize_apply, Nat.factorial_succ, Nat.cast_mul]
  rw [sum_perm_three (fun σ ↦ T (![i, j, k] ∘ σ))]
  have e1 : (![i, j, k] ∘ (1 : Equiv.Perm (Fin 3))) = ![i, j, k] := rfl
  have e2 : (![i, j, k] ∘ Equiv.swap (1 : Fin 3) 2) = ![i, k, j] := by
    ext r; fin_cases r <;> rfl
  have e3 : (![i, j, k] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)) = ![j, k, i] := by
    ext r; fin_cases r <;> rfl
  have e4 : (![i, j, k] ∘ Equiv.swap (0 : Fin 3) 1) = ![j, i, k] := by
    ext r; fin_cases r <;> rfl
  have e5 : (![i, j, k] ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)) = ![k, i, j] := by
    ext r; fin_cases r <;> rfl
  have e6 : (![i, j, k] ∘ Equiv.swap (0 : Fin 3) 2) = ![k, j, i] := by
    ext r; fin_cases r <;> rfl
  rw [e1, e2, e3, e4, e5, e6]
  norm_num [Nat.factorial]

/-- Rank-3 normalized antisymmetrization (`eq. (3e)`). -/
theorem antisymmetrize_rank3 (d : ℕ) (T : Tensor d 3) (i j k : Fin d) :
    antisymmetrize T ![i, j, k] =
      (1 / 6 : ℝ) *
        (T ![i, j, k] - T ![i, k, j] + T ![j, k, i] -
         T ![j, i, k] + T ![k, i, j] - T ![k, j, i]) := by
  simp only [antisymmetrize_apply, Nat.factorial_succ, Nat.cast_mul]
  rw [sum_perm_three (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (![i, j, k] ∘ σ))]
  have e1 : (![i, j, k] ∘ (1 : Equiv.Perm (Fin 3))) = ![i, j, k] := rfl
  have e2 : (![i, j, k] ∘ Equiv.swap (1 : Fin 3) 2) = ![i, k, j] := by
    ext r; fin_cases r <;> rfl
  have e3 : (![i, j, k] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)) = ![j, k, i] := by
    ext r; fin_cases r <;> rfl
  have e4 : (![i, j, k] ∘ Equiv.swap (0 : Fin 3) 1) = ![j, i, k] := by
    ext r; fin_cases r <;> rfl
  have e5 : (![i, j, k] ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)) = ![k, i, j] := by
    ext r; fin_cases r <;> rfl
  have e6 : (![i, j, k] ∘ Equiv.swap (0 : Fin 3) 2) = ![k, j, i] := by
    ext r; fin_cases r <;> rfl
  have s1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := by decide
  have s2 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  have s3 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = 1 := by decide
  have s4 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have s5 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) = 1 := by decide
  have s6 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  rw [e1, e2, e3, e4, e5, e6, s1, s2, s3, s4, s5, s6]
  norm_num [Nat.factorial]
  ring

/-! ### 3. Canonical correspondence with harmonic homogeneous polynomials -/

/-- The homogeneous polynomial
$P_T(X) = \sum_{i_1,\dots,i_k} T_{i_1 \dots i_k} X_{i_1} \dots X_{i_k}$
associated to a rank-$k$ tensor $T$. -/
noncomputable def tensorToPoly {d k : ℕ} : Tensor d k →ₗ[ℝ] MvPolynomial (Fin d) ℝ where
  toFun T := ∑ idx : Fin k → Fin d, T idx • ∏ r : Fin k, MvPolynomial.X (idx r)
  map_add' T₁ T₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c T := by simp [mul_smul, Finset.smul_sum]

theorem tensorToPoly_apply {d k : ℕ} (T : Tensor d k) :
    tensorToPoly T = ∑ idx : Fin k → Fin d, T idx • ∏ r : Fin k, MvPolynomial.X (idx r) := by
  unfold tensorToPoly; rfl

/-- `tensorToPoly T` is homogeneous of degree `k`. -/
theorem tensorToPoly_isHomogeneous {d k : ℕ} (T : Tensor d k) :
    (tensorToPoly T).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul]
  have hprod :
      (∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r)).IsHomogeneous k := by
    simpa using MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin k))
      (fun r ↦ MvPolynomial.X (R := ℝ) (idx r)) (fun _ ↦ 1)
      (fun r _ ↦ MvPolynomial.isHomogeneous_X ℝ (idx r))
  have hC : (MvPolynomial.C (T idx) : MvPolynomial (Fin d) ℝ).IsHomogeneous 0 :=
    @MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (T idx)
  simpa only [zero_add] using hC.mul hprod

/-- Symmetrizing a tensor does not change its associated polynomial. -/
theorem tensorToPoly_symmetrize {d k : ℕ} (T : Tensor d k) :
    tensorToPoly (symmetrize T) = tensorToPoly T := by
  simp only [tensorToPoly_apply, symmetrize_apply, ← smul_eq_mul]
  simp_rw [smul_assoc, Finset.sum_smul, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hperm : ∀ σ : Equiv.Perm (Fin k),
      (∑ idx : Fin k → Fin d,
          T (idx ∘ σ) • ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r)) =
        ∑ idx : Fin k → Fin d,
          T idx • ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r) := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))) _ _ fun idx ↦ ?_
    have hprod :
        (∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx (σ r))) =
          ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r) :=
      Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    change T (idx ∘ σ) • ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r) =
      T (idx ∘ σ) • ∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx (σ r))
    rw [hprod]
  simp_rw [hperm]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  simp [Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hfac]

/-- Iterated partial derivative extraction
$\frac{1}{k!} (\partial_{i_1} \dots \partial_{i_k} p)(0)$,
producing a symmetric rank-$k$ tensor from any polynomial $p$. -/
noncomputable def polyToSymTensor {d k : ℕ} : MvPolynomial (Fin d) ℝ →ₗ[ℝ] Tensor d k where
  toFun p idx :=
    ((Nat.factorial k : ℝ))⁻¹ *
      MvPolynomial.eval 0 ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) p)
  map_add' p₁ p₂ := by
    ext idx
    have hfold : ∀ (l : List (Fin d)) (q₁ q₂ : MvPolynomial (Fin d) ℝ),
        l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (q₁ + q₂) =
          l.foldr (fun i q ↦ MvPolynomial.pderiv i q) q₁ +
            l.foldr (fun i q ↦ MvPolynomial.pderiv i q) q₂ := by
      intro l q₁ q₂
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    simp [hfold, mul_add]
  map_smul' c p := by
    ext idx
    have hfold : ∀ (l : List (Fin d)) (q : MvPolynomial (Fin d) ℝ),
        l.foldr (fun i q' ↦ MvPolynomial.pderiv i q') (c • q) =
          c • l.foldr (fun i q' ↦ MvPolynomial.pderiv i q') q := by
      intro l q
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    simp [hfold]
    ring

theorem polyToSymTensor_apply {d k : ℕ} (p : MvPolynomial (Fin d) ℝ) (idx : Fin k → Fin d) :
    polyToSymTensor p idx =
      ((Nat.factorial k : ℝ))⁻¹ *
        MvPolynomial.eval 0 ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) p) := by
  unfold polyToSymTensor; rfl

private lemma foldr_pderiv_perm {d : ℕ} {l₁ l₂ : List (Fin d)} (h : l₁.Perm l₂)
    (p : MvPolynomial (Fin d) ℝ) :
    l₁.foldr (fun i q ↦ MvPolynomial.pderiv i q) p =
      l₂.foldr (fun i q ↦ MvPolynomial.pderiv i q) p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [MvPolynomial.pderiv_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `polyToSymTensor p` is always totally symmetric. -/
theorem polyToSymTensor_mem_symTensor {d k : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    polyToSymTensor p ∈ symTensor d k := by
  intro σ idx
  simp only [polyToSymTensor_apply]
  congr 2
  exact foldr_pderiv_perm (Equiv.Perm.ofFn_comp_perm σ idx) p

private noncomputable def succAbovePerm {k : ℕ} (r : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  Equiv.ofBijective
    (Fin.cases (motive := fun _ ↦ Fin (k + 1)) r r.succAbove)
    ((Finite.injective_iff_bijective).1 fun a b ↦ by
      refine Fin.cases ?_ (fun sa ↦ ?_) a <;> refine Fin.cases ?_ (fun sb ↦ ?_) b <;>
        intro hab
      · rfl
      · exact absurd hab.symm (Fin.succAbove_ne r sb)
      · exact absurd hab (Fin.succAbove_ne r sa)
      · exact congrArg Fin.succ (Fin.succAbove_right_injective hab))

private lemma succAbovePerm_zero {k : ℕ} (r : Fin (k + 1)) :
    succAbovePerm r 0 = r :=
  Equiv.ofBijective_apply _ _ 0

private lemma succAbovePerm_succ {k : ℕ} (r : Fin (k + 1)) (s : Fin k) :
    succAbovePerm r s.succ = r.succAbove s :=
  Equiv.ofBijective_apply _ _ s.succ

private noncomputable def insertAt {d k : ℕ} (r : Fin (k + 1)) (a : Fin d)
    (idx' : Fin k → Fin d) : Fin (k + 1) → Fin d :=
  (Fin.cons a idx') ∘ (succAbovePerm r).symm

private lemma insertAt_same {d k : ℕ} (r : Fin (k + 1)) (a : Fin d) (idx' : Fin k → Fin d) :
    insertAt r a idx' r = a := by
  dsimp only [insertAt, Function.comp_apply]
  nth_rw 2 [← succAbovePerm_zero r]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma insertAt_succAbove {d k : ℕ} (r : Fin (k + 1)) (a : Fin d) (idx' : Fin k → Fin d)
    (s : Fin k) :
    insertAt r a idx' (r.succAbove s) = idx' s := by
  dsimp only [insertAt, Function.comp_apply]
  rw [← succAbovePerm_succ r s, Equiv.symm_apply_apply]
  rfl

private lemma insertAt_comp_succAbovePerm {d k : ℕ} (r : Fin (k + 1)) (i : Fin d)
    (idx' : Fin k → Fin d) :
    (insertAt r i idx') ∘ (succAbovePerm r) = Fin.cons i idx' := by
  ext x
  simp [insertAt]

private noncomputable def insertAtEquiv {d k : ℕ} (r : Fin (k + 1)) :
    (Fin (k + 1) → Fin d) ≃ Fin d × (Fin k → Fin d) where
  toFun idx := (idx r, fun s ↦ idx (r.succAbove s))
  invFun p := insertAt r p.1 p.2
  left_inv idx := by
    funext x
    dsimp only
    by_cases hx : x = r
    · rw [hx, insertAt_same]
    · rcases Fin.exists_succAbove_eq hx with ⟨s, rfl⟩
      exact insertAt_succAbove r (idx r) _ s
  right_inv p :=
    Prod.ext (insertAt_same r p.1 p.2) (funext fun s ↦ insertAt_succAbove r p.1 p.2 s)

private lemma pderiv_prod_finset {d ι : Type*} [DecidableEq ι]
    (i : d) (s : Finset ι) (f : ι → MvPolynomial d ℝ) :
    MvPolynomial.pderiv i (∏ r ∈ s, f r) =
      ∑ r ∈ s, (∏ x ∈ s.erase r, f x) * MvPolynomial.pderiv i (f r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hne : a ≠ r := (ne_of_mem_of_not_mem hr ha).symm
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      ring

/-- Derivative of the polynomial associated to a symmetric rank-`(k + 1)` tensor. -/
theorem pderiv_tensorToPoly {d k : ℕ} {T : Tensor d (k + 1)} (hT : T ∈ symTensor d (k + 1))
    (i : Fin d) :
    MvPolynomial.pderiv i (tensorToPoly T) =
      ((k + 1 : ℕ) : ℝ) • tensorToPoly (fun idx' : Fin k → Fin d ↦ T (Fin.cons i idx')) := by
  classical
  rw [tensorToPoly_apply, map_sum]
  have hterm : ∀ idx : Fin (k + 1) → Fin d,
      MvPolynomial.pderiv i (T idx • ∏ r : Fin (k + 1), MvPolynomial.X (R := ℝ) (idx r)) =
        ∑ r : Fin (k + 1),
          (if idx r = i then T idx else 0) •
            ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx (r.succAbove s)) := by
    intro idx
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, pderiv_prod_finset]
    simp only [MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hprod_eq :
        ∏ x ∈ Finset.univ.erase r, MvPolynomial.X (R := ℝ) (idx x) =
          ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx (r.succAbove s)) := by
      have hmul :=
        Finset.mul_prod_erase Finset.univ (fun x : Fin (k + 1) ↦ MvPolynomial.X (R := ℝ) (idx x))
          (Finset.mem_univ r)
      rw [Fin.prod_univ_succAbove _ r] at hmul
      exact mul_left_cancel₀ (MvPolynomial.X_ne_zero (idx r)) hmul
    rw [hprod_eq]
    split_ifs with h
    · simp [MvPolynomial.smul_eq_C_mul]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hslice : ∀ r : Fin (k + 1),
      (∑ idx : Fin (k + 1) → Fin d,
          (if idx r = i then T idx else 0) •
            ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx (r.succAbove s))) =
        tensorToPoly (fun idx' : Fin k → Fin d ↦ T (Fin.cons i idx')) := by
    intro r
    rw [← (insertAtEquiv r).symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [insertAtEquiv, Equiv.coe_fn_symm_mk, insertAt_same, insertAt_succAbove, ↓reduceIte,
        tensorToPoly_apply]
      refine Finset.sum_congr rfl fun idx' _ ↦ ?_
      have hsym : T (insertAt r i idx') = T (Fin.cons i idx') := by
        rw [← insertAt_comp_succAbovePerm r i idx']
        exact (hT (succAbovePerm r) (insertAt r i idx')).symm
      rw [hsym]
    · intro a _ ha
      simp [insertAtEquiv, insertAt_same, ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

private lemma foldr_pderiv_smul {d : ℕ} (l : List (Fin d)) (c : ℝ)
    (q : MvPolynomial (Fin d) ℝ) :
    l.foldr (fun i p ↦ MvPolynomial.pderiv i p) (c • q) =
      c • l.foldr (fun i p ↦ MvPolynomial.pderiv i p) q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldr_cons, ih, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
      List.foldr_cons, MvPolynomial.smul_eq_C_mul]

/-- Iterated partial derivatives of `tensorToPoly T` for `T ∈ symTensor d k` recover
`k! * T idx`. -/
theorem foldr_pderiv_tensorToPoly {d : ℕ} :
    ∀ {k : ℕ} {T : Tensor d k}, T ∈ symTensor d k → ∀ idx : Fin k → Fin d,
      (List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) (tensorToPoly T) =
        MvPolynomial.C ((Nat.factorial k : ℝ) * T idx)
  | 0, T, _, idx => by
    have hidx : idx = Fin.elim0 := Subsingleton.elim _ _
    subst hidx
    have hdef : (default : Fin 0 → Fin d) = Fin.elim0 := Subsingleton.elim _ _
    simp [tensorToPoly_apply, hdef, MvPolynomial.smul_eq_C_mul]
  | k + 1, T, hT, idx => by
    have hcons : List.ofFn idx = idx 0 :: List.ofFn (fun s : Fin k ↦ idx s.succ) :=
      List.ofFn_succ
    rw [hcons, List.foldr_cons]
    have hslice_sym : (fun idx' : Fin k → Fin d ↦ T (Fin.cons (idx 0) idx')) ∈ symTensor d k := by
      intro σ idx'
      let σ' : Equiv.Perm (Fin (k + 1)) :=
        { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
          invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
          left_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x
          right_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x }
      have hcomp :
          (fun idx'' : Fin k → Fin d ↦ T (Fin.cons (idx 0) idx'')) (idx' ∘ σ) =
            T ((Fin.cons (idx 0) idx') ∘ σ') :=
        congrArg T (funext fun x ↦ Fin.cases rfl (fun _ ↦ rfl) x)
      rw [hcomp]
      exact hT σ' (Fin.cons (idx 0) idx')
    have hcomm :
        (List.ofFn (fun s : Fin k ↦ idx s.succ)).foldr
          (fun i q ↦ MvPolynomial.pderiv i q) (MvPolynomial.pderiv (idx 0) (tensorToPoly T)) =
        MvPolynomial.pderiv (idx 0)
          ((List.ofFn (fun s : Fin k ↦ idx s.succ)).foldr
            (fun i q ↦ MvPolynomial.pderiv i q) (tensorToPoly T)) := by
      have hl :
          (idx 0 :: List.ofFn (fun s : Fin k ↦ idx s.succ)).Perm
            (List.ofFn (fun s : Fin k ↦ idx s.succ) ++ [idx 0]) :=
        (List.perm_append_singleton _ _).symm
      have h1 := foldr_pderiv_perm hl (tensorToPoly T)
      simpa [List.foldr_append] using h1.symm
    rw [← hcomm, pderiv_tensorToPoly hT (idx 0), foldr_pderiv_smul,
      foldr_pderiv_tensorToPoly hslice_sym (fun s : Fin k ↦ idx s.succ)]
    have hidx_eq : Fin.cons (idx 0) (fun s : Fin k ↦ idx s.succ) = idx := Fin.cons_self_tail idx
    rw [hidx_eq, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul, Nat.factorial_succ,
      Nat.cast_mul]
    ring_nf

/-- `polyToSymTensor` is a left inverse to `tensorToPoly` on `symTensor d k`. -/
theorem polyToSymTensor_tensorToPoly {d k : ℕ} {T : Tensor d k} (hT : T ∈ symTensor d k) :
    polyToSymTensor (tensorToPoly T) = T := by
  ext idx
  rw [polyToSymTensor_apply, foldr_pderiv_tensorToPoly hT idx, MvPolynomial.eval_C]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- `tensorToPoly` is a right inverse to `polyToSymTensor` on homogeneous polynomials of
degree `k`. -/
theorem tensorToPoly_polyToSymTensor {d : ℕ} {k : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous k) :
    tensorToPoly (k := k) (polyToSymTensor (k := k) p) = p := by
  induction k generalizing p with
  | zero =>
    rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp
    rw [hp]
    simp [tensorToPoly_apply, polyToSymTensor_apply, MvPolynomial.smul_eq_C_mul]
  | succ k ih =>
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) hk
    dsimp only
    have heuler :
        ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i p =
          ((k + 1 : ℕ) : ℝ) • p := by
      simpa [MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul] using hp.sum_X_mul_pderiv
    have hderiv : ∀ i : Fin d,
        tensorToPoly (k := k) (polyToSymTensor (k := k) (MvPolynomial.pderiv i p)) =
          MvPolynomial.pderiv i p := by
      intro i
      have hpi : (MvPolynomial.pderiv i p).IsHomogeneous k := by
        have hpi0 := hp.pderiv (i := i)
        rwa [Nat.add_sub_cancel] at hpi0
      exact ih hpi
    have hsum_eq :
        (∑ i : Fin d, MvPolynomial.X (R := ℝ) i *
            tensorToPoly (k := k) (polyToSymTensor (k := k) (MvPolynomial.pderiv i p))) =
          ((k + 1 : ℕ) : ℝ) • p := by
      calc
        (∑ i : Fin d, MvPolynomial.X (R := ℝ) i *
            tensorToPoly (k := k) (polyToSymTensor (k := k) (MvPolynomial.pderiv i p))) =
            ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i p :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hderiv i]
        _ = ((k + 1 : ℕ) : ℝ) • p := heuler
    rw [← hsum_eq, MvPolynomial.smul_eq_C_mul]
    simp only [tensorToPoly_apply, polyToSymTensor_apply, Finset.mul_sum]
    have hsplit :
        (∑ idx : Fin (k + 1) → Fin d,
            (((Nat.factorial (k + 1) : ℝ))⁻¹ *
                MvPolynomial.eval 0
                  ((List.ofFn idx).foldr (fun j q ↦ MvPolynomial.pderiv j q) p)) •
              ∏ r : Fin (k + 1), MvPolynomial.X (R := ℝ) (idx r)) =
          ∑ i : Fin d, ∑ idx' : Fin k → Fin d,
            (((Nat.factorial (k + 1) : ℝ))⁻¹ *
                MvPolynomial.eval 0
                  ((List.ofFn (Fin.cons i idx')).foldr (fun j q ↦ MvPolynomial.pderiv j q) p)) •
              ∏ r : Fin (k + 1), MvPolynomial.X (R := ℝ) (Fin.cons i idx' r) := by
      rw [← (insertAtEquiv (0 : Fin (k + 1))).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
      have heq : insertAt (0 : Fin (k + 1)) i idx' = Fin.cons i idx' := by
        funext x
        refine Fin.cases ?_ (fun s ↦ ?_) x
        · exact insertAt_same 0 i idx'
        · have hs : (s.succ : Fin (k + 1)) = (0 : Fin (k + 1)).succAbove s := rfl
          rw [hs, insertAt_succAbove]
          rfl
      change
        (((Nat.factorial (k + 1) : ℝ))⁻¹ *
            MvPolynomial.eval 0
              ((List.ofFn (insertAt (0 : Fin (k + 1)) i idx')).foldr
                (fun j q ↦ MvPolynomial.pderiv j q) p)) •
          ∏ r : Fin (k + 1), MvPolynomial.X (R := ℝ) (insertAt (0 : Fin (k + 1)) i idx' r) = _
      rw [heq]
    rw [← Finset.mul_sum, hsplit, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx' _ ↦ ?_
    have hprod :
        ∏ r : Fin (k + 1), MvPolynomial.X (R := ℝ) (Fin.cons i idx' r) =
          MvPolynomial.X (R := ℝ) i * ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx' s) :=
      Fin.prod_univ_succ _
    have hfold :
        (List.ofFn (Fin.cons i idx')).foldr (fun j q ↦ MvPolynomial.pderiv j q) p =
          (List.ofFn idx').foldr (fun j q ↦ MvPolynomial.pderiv j q) (MvPolynomial.pderiv i p) := by
      rw [List.ofFn_succ, List.foldr_cons]
      have hcomm : ∀ (l : List (Fin d)) (q : MvPolynomial (Fin d) ℝ),
          MvPolynomial.pderiv i (l.foldr (fun j q' ↦ MvPolynomial.pderiv j q') q) =
            l.foldr (fun j q' ↦ MvPolynomial.pderiv j q') (MvPolynomial.pderiv i q) := by
        intro l q
        induction l with
        | nil => rfl
        | cons a t ih => simp [ih, MvPolynomial.pderiv_comm i a]
      exact hcomm (List.ofFn idx') p
    rw [hprod, hfold, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, MvPolynomial.C_mul, MvPolynomial.C_mul]
    have hinv :
        (MvPolynomial.C (σ := Fin d) (((k + 1 : ℕ) : ℝ))) *
          (MvPolynomial.C (σ := Fin d) (((k + 1 : ℕ) : ℝ))⁻¹) = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hk, MvPolynomial.C_1]
    calc
      MvPolynomial.C (((k + 1 : ℕ) : ℝ)) *
          (MvPolynomial.C (((k + 1 : ℕ) : ℝ))⁻¹ * MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
            MvPolynomial.C
              (MvPolynomial.eval 0
                ((List.ofFn idx').foldr (fun j q ↦ MvPolynomial.pderiv j q)
                  (MvPolynomial.pderiv i p))) *
            (MvPolynomial.X (R := ℝ) i * ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx' s)))
        = (MvPolynomial.C (((k + 1 : ℕ) : ℝ)) * MvPolynomial.C (((k + 1 : ℕ) : ℝ))⁻¹) *
            (MvPolynomial.X (R := ℝ) i *
              (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹) *
                MvPolynomial.C
                  (MvPolynomial.eval 0
                    ((List.ofFn idx').foldr (fun j q ↦ MvPolynomial.pderiv j q)
                      (MvPolynomial.pderiv i p))) *
                ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx' s))) := by ring
      _ = MvPolynomial.X (R := ℝ) i *
            (MvPolynomial.C ((Nat.factorial k : ℝ)⁻¹ *
              MvPolynomial.eval 0
                ((List.ofFn idx').foldr (fun j q ↦ MvPolynomial.pderiv j q)
                  (MvPolynomial.pderiv i p))) *
              ∏ s : Fin k, MvPolynomial.X (R := ℝ) (idx' s)) := by
          rw [hinv, one_mul, ← MvPolynomial.C_mul]

/-- The Laplacian of `tensorToPoly T` for a symmetric rank-`(m + 2)` tensor equals
`(m + 2)(m + 1)` times the polynomial of its metric trace `traceContract T`. -/
theorem laplacian_tensorToPoly {d m : ℕ} {T : Tensor d (m + 2)} (hT : T ∈ symTensor d (m + 2)) :
    MvPolynomial.laplacian (tensorToPoly T) =
      (((m + 2) * (m + 1) : ℕ) : ℝ) • tensorToPoly (traceContract T) := by
  rw [MvPolynomial.laplacian_apply]
  have hslice_sym : ∀ i : Fin d,
      (fun idx' : Fin (m + 1) → Fin d ↦ T (Fin.cons i idx')) ∈ symTensor d (m + 1) := by
    intro i σ idx'
    let σ' : Equiv.Perm (Fin (m + 2)) :=
      { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
        invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
        left_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x
        right_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x }
    have hcomp :
        (fun idx'' : Fin (m + 1) → Fin d ↦ T (Fin.cons i idx'')) (idx' ∘ σ) =
          T ((Fin.cons i idx') ∘ σ') :=
      congrArg T (funext fun x ↦ Fin.cases rfl (fun _ ↦ rfl) x)
    rw [hcomp]
    exact hT σ' (Fin.cons i idx')
  have hterm : ∀ i : Fin d,
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (tensorToPoly T)) =
        (((m + 2) * (m + 1) : ℕ) : ℝ) •
          tensorToPoly (fun idx'' : Fin m → Fin d ↦ T (Fin.cons i (Fin.cons i idx''))) := by
    intro i
    rw [pderiv_tensorToPoly hT i, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
      pderiv_tensorToPoly (hslice_sym i) i, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      ← mul_assoc, ← MvPolynomial.C_mul, Nat.cast_mul]
  simp_rw [hterm, ← Finset.smul_sum]
  congr 1
  simp only [tensorToPoly_apply, traceContract_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- Canonical linear isomorphism between totally traceless symmetric rank-`k` tensors
$\square^{\vee k}$ and harmonic homogeneous polynomials of degree `k`. -/
@[expose] noncomputable def tracelessSymHarmonicEquiv (d k : ℕ) :
    tracelessSymTensor d k ≃ₗ[ℝ] MvPolynomial.harmonicSubmodule (Fin d) ℝ k where
  toFun T :=
    ⟨tensorToPoly T.1, by
      rw [MvPolynomial.mem_harmonicSubmodule_iff]
      refine ⟨tensorToPoly_isHomogeneous T.1, ?_⟩
      cases k with
      | zero =>
        exact (tensorToPoly_isHomogeneous T.1).laplacian_eq_zero_of_le_one (by decide)
      | succ k' =>
        cases k' with
        | zero =>
          exact (tensorToPoly_isHomogeneous T.1).laplacian_eq_zero_of_le_one (by decide)
        | succ m =>
          rcases (mem_tracelessSymTensor_add_two_iff).1 T.2 with ⟨hsym, htr⟩
          rw [laplacian_tensorToPoly hsym, htr, map_zero, smul_zero]⟩
  map_add' T₁ T₂ := by ext; simp
  map_smul' c T := by ext; simp
  invFun p :=
    ⟨polyToSymTensor p.1, by
      rcases (MvPolynomial.mem_harmonicSubmodule_iff).1 p.2 with ⟨hhom, hlap⟩
      cases k with
      | zero => exact polyToSymTensor_mem_symTensor p.1
      | succ k' =>
        cases k' with
        | zero => exact polyToSymTensor_mem_symTensor p.1
        | succ m =>
          rw [mem_tracelessSymTensor_add_two_iff]
          refine ⟨polyToSymTensor_mem_symTensor p.1, ?_⟩
          have hsym := polyToSymTensor_mem_symTensor (d := d) (k := m + 2) p.1
          have htr_sym :
              traceContract (d := d) (k := m)
                (polyToSymTensor (d := d) (k := m + 2) p.1) ∈ symTensor d m := by
            intro σ idx
            let σ' : Equiv.Perm (Fin (m + 2)) :=
              { toFun := Fin.cases 0 (Fin.cases 1 (fun s ↦ (σ s).succ.succ))
                invFun := Fin.cases 0 (Fin.cases 1 (fun s ↦ (σ.symm s).succ.succ))
                left_inv := fun x ↦
                  Fin.cases rfl (fun y ↦ Fin.cases rfl (fun s ↦ by simp) y) x
                right_inv := fun x ↦
                  Fin.cases rfl (fun y ↦ Fin.cases rfl (fun s ↦ by simp) y) x }
            have hcomp_a : ∀ a : Fin d,
                (Fin.cons a (Fin.cons a (idx ∘ σ))) =
                  (Fin.cons a (Fin.cons a idx)) ∘ σ' := fun a ↦
              funext fun x ↦ Fin.cases rfl (fun y ↦ Fin.cases rfl (fun _ ↦ rfl) y) x
            simp only [traceContract_apply]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hcomp_a a]
            exact hsym σ' (Fin.cons a (Fin.cons a idx))
          have hlap_eq := laplacian_tensorToPoly hsym
          rw [tensorToPoly_polyToSymTensor hhom, hlap, eq_comm] at hlap_eq
          have hpos : (((m + 2) * (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hpoly_zero :
              tensorToPoly (d := d) (k := m)
                (traceContract (d := d) (k := m)
                  (polyToSymTensor (d := d) (k := m + 2) p.1)) = 0 :=
            smul_eq_zero.1 hlap_eq |>.resolve_left hpos
          rw [← polyToSymTensor_tensorToPoly htr_sym, hpoly_zero, LinearMap.map_zero]⟩
  left_inv T :=
    Subtype.ext (polyToSymTensor_tensorToPoly (tracelessSymTensor_le_symTensor d k T.2))
  right_inv p := by
    change (⟨tensorToPoly (k := k) (polyToSymTensor (k := k) p.1), _⟩ :
      MvPolynomial.harmonicSubmodule (Fin d) ℝ k) = p
    exact Subtype.ext
      (tensorToPoly_polyToSymTensor (d := d) (k := k) (p := p.1)
        (MvPolynomial.mem_harmonicSubmodule_iff.1 p.2).1)

end Papers.arxiv_2410_11678
