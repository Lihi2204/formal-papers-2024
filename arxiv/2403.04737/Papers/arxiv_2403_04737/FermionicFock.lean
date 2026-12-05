module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian L. Cortes, Dario Rocca, Jerome
   Gonthier, Pauline J. Ollitrault, Robert M. Parrish, Gian-Luca R. Anselmetti, Matthias
   Degroote, Nikolaj Moll, Raffaele Santagati, Michael Streif, "Assessing the query complexity
   limits of quantum phase estimation using symmetry aware spectral bounds", arXiv:2403.04737,
   https://arxiv.org/abs/2403.04737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2403_04737.SymmetryBounds

/-!
# Fermionic Fock Space, CAR Algebra, Majorana Operators, and Spin Symmetries

This module builds the genuine finite-dimensional fermionic Fock space `FockSpace N` of dimension
`4^N` for `N` spatial orbitals (`2 * N` spin-orbitals) via the Jordan–Wigner representation, and
formalizes the canonical anticommutation relations (CAR), Majorana operators, particle-number and
`SU(2)` spin symmetry operators `(N̂, Ŝ_z, Ŝ²)` (`main.tex:251-255`), and the `(η_α, η_β)`
symmetry-sector decomposition as a `SymmetryDecomposition`.

## Main definitions

- `Papers.arxiv_2403_04737.Spin` and `Papers.arxiv_2403_04737.SpinOrbital`: spin labels
  `α, β` and spin-orbital indices `Fin N × Spin`.
- `Papers.arxiv_2403_04737.FockSpace`: `EuclideanSpace ℂ (SpinOrbital N → Bool)` (`dim = 4^N`).
- `Papers.arxiv_2403_04737.annihilate` and `Papers.arxiv_2403_04737.create`: fermionic
  annihilation and creation operators `â_{pσ}` and `â†_{pσ}`.
- `Papers.arxiv_2403_04737.majorana0` and `Papers.arxiv_2403_04737.majorana1`: Hermitian
  unitary Majorana operators `γ̂_{pσ,0}` and `γ̂_{pσ,1}`.
- `Papers.arxiv_2403_04737.totalNumOp`, `Papers.arxiv_2403_04737.spinZOp`,
  `Papers.arxiv_2403_04737.spinPlusOp`, `Papers.arxiv_2403_04737.spinMinusOp`,
  `Papers.arxiv_2403_04737.spinSqOp`: electronic structure symmetry operators
  (`main.tex:251-255`).
- `Papers.arxiv_2403_04737.spinNumberDecomp`: orthogonal `SymmetryDecomposition` of
  `FockSpace N` into `(η_α, η_β)` particle-number and spin-projection sectors.

## Main results

- `Papers.arxiv_2403_04737.annihilate_anticomm`, `Papers.arxiv_2403_04737.create_anticomm`,
  `Papers.arxiv_2403_04737.annihilate_create_anticomm`: canonical anticommutation relations.
- `Papers.arxiv_2403_04737.majorana_pair_eq` and `Papers.arxiv_2403_04737.majorana_pair_diag`:
  identities linking `(i / 2) γ̂_{i,0} γ̂_{j,1}` to fermionic operators.
- `Papers.arxiv_2403_04737.spinSqOp_eq_minus_plus`,
  `Papers.arxiv_2403_04737.commute_excitation_spinSqOp`, and
  `Papers.arxiv_2403_04737.symmetries_pairwise_commute`: `SU(2)` Casimir identity and
  commutation of spin-free excitations with `(N̂, Ŝ_z, Ŝ²)`.
-/

public section

namespace Papers.arxiv_2403_04737

open scoped InnerProductSpace

/-- Electronic spin label: spin-up (`alpha`) or spin-down (`beta`). -/
inductive Spin : Type
  | alpha
  | beta
  deriving DecidableEq

instance : Fintype Spin where
  elems := {.alpha, .beta}
  complete x := by cases x <;> simp

lemma Spin.sum_univ {M : Type*} [AddCommMonoid M] (f : Spin → M) :
    ∑ σ : Spin, f σ = f .alpha + f .beta := by
  change (({.alpha, .beta} : Finset Spin).sum f) = f .alpha + f .beta
  rw [Finset.sum_pair (by decide)]

/-- A spin-orbital index for `N` spatial orbitals: a spatial orbital `p : Fin N` paired with a
spin `σ : Spin`. -/
abbrev SpinOrbital (N : ℕ) : Type := Fin N × Spin

/-- Canonical linear index `Fin N × Spin ↪ Fin (2 * N)` placing all `α` orbitals before all `β`
orbitals. -/
def spinOrbitalIdx {N : ℕ} (i : SpinOrbital N) : Fin (2 * N) :=
  match i.2 with
  | .alpha => ⟨i.1.1, by have := i.1.2; omega⟩
  | .beta => ⟨N + i.1.1, by have := i.1.2; omega⟩

lemma spinOrbitalIdx_injective {N : ℕ} : Function.Injective (@spinOrbitalIdx N) := by
  intro ⟨p, σ⟩ ⟨q, τ⟩ h
  have hp := p.2
  have hq := q.2
  cases σ <;> cases τ <;> simp only [spinOrbitalIdx, Fin.mk.injEq] at h
  · exact Prod.ext (Fin.ext h) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl

/-- An occupation-number configuration on `2 * N` spin-orbitals (`true` = occupied). -/
abbrev FockConfig (N : ℕ) : Type := SpinOrbital N → Bool

/-- The `4^N`-dimensional fermionic Fock space for `N` spatial orbitals. -/
abbrev FockSpace (N : ℕ) : Type := EuclideanSpace ℂ (FockConfig N)

/-- The computational occupation-number basis vector `|n⟩` in `FockSpace N`. -/
noncomputable def fockBasis {N : ℕ} (n : FockConfig N) : FockSpace N :=
  EuclideanSpace.single n (1 : ℂ)

/-- The vacuum state `|0⟩` with all spin-orbitals unoccupied. -/
noncomputable def vacuumState (N : ℕ) : FockSpace N :=
  fockBasis (fun _ ↦ false)

lemma fockBasis_ofLp {N : ℕ} (n m : FockConfig N) :
    (fockBasis n).ofLp m = if m = n then 1 else 0 := by
  simp [fockBasis, PiLp.single_apply, eq_comm]

lemma inner_fockBasis {N : ℕ} (n m : FockConfig N) :
    ⟪fockBasis n, fockBasis m⟫_ℂ = if m = n then 1 else 0 := by
  simp [fockBasis, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

lemma norm_fockBasis {N : ℕ} (n : FockConfig N) : ‖fockBasis n‖ = 1 := by
  simp [fockBasis]

lemma fockSpace_eq_sum_fockBasis {N : ℕ} (x : FockSpace N) :
    x = ∑ n : FockConfig N, x.ofLp n • fockBasis n := by
  ext m
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    fockBasis_ofLp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Two bounded linear operators on `FockSpace N` agree iff they agree on every occupation basis
vector `fockBasis n`. -/
lemma fockCLM_ext {N : ℕ} {A B : FockSpace N →L[ℂ] FockSpace N}
    (h : ∀ n : FockConfig N, A (fockBasis n) = B (fockBasis n)) : A = B := by
  ext x
  conv_lhs => rw [fockSpace_eq_sum_fockBasis x]
  conv_rhs => rw [fockSpace_eq_sum_fockBasis x]
  simp only [map_sum, map_smul, h]

section JordanWigner

variable {N : ℕ}

/-- Number of occupied spin-orbitals strictly preceding `i` in the Jordan–Wigner ordering. -/
def jwParity (i : SpinOrbital N) (n : FockConfig N) : ℕ :=
  (Finset.univ.filter fun j : SpinOrbital N ↦ spinOrbitalIdx j < spinOrbitalIdx i ∧ n j = true).card

/-- The Jordan–Wigner phase `(-1)^(jwParity i n) ∈ {±1}`. -/
def jwSign (i : SpinOrbital N) (n : FockConfig N) : ℂ :=
  (-1 : ℂ) ^ jwParity i n

lemma jwSign_mul_self (i : SpinOrbital N) (n : FockConfig N) :
    jwSign i n * jwSign i n = 1 := by
  unfold jwSign
  rw [← mul_pow]
  norm_num

lemma star_jwSign (i : SpinOrbital N) (n : FockConfig N) :
    star (jwSign i n) = jwSign i n := by
  unfold jwSign
  simp

lemma jwParity_update_self (i : SpinOrbital N) (n : FockConfig N) (b : Bool) :
    jwParity i (Function.update n i b) = jwParity i n := by
  unfold jwParity
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlt, hocc⟩
  · refine ⟨hlt, ?_⟩
    have hne : j ≠ i := fun h ↦ (lt_irrefl _) (h ▸ hlt)
    rwa [Function.update_of_ne hne] at hocc
  · refine ⟨hlt, ?_⟩
    have hne : j ≠ i := fun h ↦ (lt_irrefl _) (h ▸ hlt)
    rwa [Function.update_of_ne hne]

lemma jwSign_update_self (i : SpinOrbital N) (n : FockConfig N) (b : Bool) :
    jwSign i (Function.update n i b) = jwSign i n := by
  unfold jwSign
  rw [jwParity_update_self]

lemma jwParity_update_of_lt {i j : SpinOrbital N} (hlt : spinOrbitalIdx i < spinOrbitalIdx j)
    (n : FockConfig N) (b : Bool) :
    jwParity i (Function.update n j b) = jwParity i n := by
  unfold jwParity
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hk, hocc⟩
  · refine ⟨hk, ?_⟩
    have hne : k ≠ j := fun h ↦ absurd (h ▸ hk.trans hlt) (lt_irrefl _)
    rwa [Function.update_of_ne hne] at hocc
  · refine ⟨hk, ?_⟩
    have hne : k ≠ j := fun h ↦ absurd (h ▸ hk.trans hlt) (lt_irrefl _)
    rwa [Function.update_of_ne hne]

lemma jwSign_update_of_lt {i j : SpinOrbital N} (hlt : spinOrbitalIdx i < spinOrbitalIdx j)
    (n : FockConfig N) (b : Bool) :
    jwSign i (Function.update n j b) = jwSign i n := by
  unfold jwSign
  rw [jwParity_update_of_lt hlt]

lemma jwParity_update_false_of_gt {i j : SpinOrbital N} (hlt : spinOrbitalIdx j < spinOrbitalIdx i)
    {n : FockConfig N} (hj : n j = true) :
    jwParity i (Function.update n j false) + 1 = jwParity i n := by
  unfold jwParity
  set s := Finset.univ.filter fun k : SpinOrbital N ↦
    spinOrbitalIdx k < spinOrbitalIdx i ∧ Function.update n j false k = true
  set t := Finset.univ.filter fun k : SpinOrbital N ↦
    spinOrbitalIdx k < spinOrbitalIdx i ∧ n k = true
  have hj_not : j ∉ s := by simp [s]
  have ht_eq : insert j s = t := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, s, t]
    by_cases hkj : k = j
    · subst hkj; simp [hlt, hj]
    · simp [hkj]
  rw [← ht_eq, Finset.card_insert_of_notMem hj_not]

lemma jwParity_update_true_of_gt {i j : SpinOrbital N} (hlt : spinOrbitalIdx j < spinOrbitalIdx i)
    {n : FockConfig N} (hj : n j = false) :
    jwParity i (Function.update n j true) = jwParity i n + 1 := by
  have h1 := jwParity_update_false_of_gt (n := Function.update n j true) hlt (by simp)
  have h2 : Function.update (Function.update n j true) j false = n := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [hj]
    · simp [Function.update_of_ne hkj]
  rw [h2] at h1
  exact h1.symm

lemma jwSign_update_false_of_gt {i j : SpinOrbital N} (hlt : spinOrbitalIdx j < spinOrbitalIdx i)
    {n : FockConfig N} (hj : n j = true) :
    jwSign i (Function.update n j false) = -jwSign i n := by
  unfold jwSign
  rw [← jwParity_update_false_of_gt hlt hj, pow_succ]
  ring

lemma jwSign_update_true_of_gt {i j : SpinOrbital N} (hlt : spinOrbitalIdx j < spinOrbitalIdx i)
    {n : FockConfig N} (hj : n j = false) :
    jwSign i (Function.update n j true) = -jwSign i n := by
  unfold jwSign
  rw [jwParity_update_true_of_gt hlt hj, pow_succ]
  ring

/-- The fermionic annihilation operator `â_i` on `FockSpace N` in the Jordan–Wigner
representation. -/
noncomputable def annihilate (i : SpinOrbital N) : FockSpace N →L[ℂ] FockSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun m ↦
        if m i = false then jwSign i m * x.ofLp (Function.update m i true) else 0
      map_add' := fun x y ↦ by
        ext m
        by_cases hm : m i = false <;> simp [hm, mul_add]
      map_smul' := fun c x ↦ by
        ext m
        by_cases hm : m i = false
        · simp [hm]; ring
        · simp [hm] }

/-- The fermionic creation operator `â†_i = star (â_i)` on `FockSpace N`. -/
noncomputable def create (i : SpinOrbital N) : FockSpace N →L[ℂ] FockSpace N :=
  star (annihilate i)

lemma star_annihilate (i : SpinOrbital N) : star (annihilate i) = create i := by rfl

lemma star_create (i : SpinOrbital N) : star (create i) = annihilate i := by
  rw [← star_annihilate, star_star]

lemma adjoint_annihilate (i : SpinOrbital N) :
    ContinuousLinearMap.adjoint (annihilate i) = create i := by rfl

lemma adjoint_create (i : SpinOrbital N) :
    ContinuousLinearMap.adjoint (create i) = annihilate i := star_create i

lemma annihilate_fockBasis (i : SpinOrbital N) (n : FockConfig N) :
    annihilate i (fockBasis n) =
      if n i = true then jwSign i n • fockBasis (Function.update n i false) else 0 := by
  ext m
  change (if m i = false then jwSign i m * (fockBasis n).ofLp (Function.update m i true) else 0) =
    (if n i = true then jwSign i n • fockBasis (Function.update n i false) else 0).ofLp m
  by_cases hn : n i = true
  · simp only [hn, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockBasis_ofLp]
    by_cases hm : m i = false
    · simp only [hm, ↓reduceIte]
      by_cases heq : m = Function.update n i false
      · subst heq
        have hupd : Function.update (Function.update n i false) i true = n := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hn]
          · simp [Function.update_of_ne hki]
        simp [hupd, jwSign_update_self]
      · have hne : Function.update m i true ≠ n := by
          intro h
          apply heq
          ext k
          by_cases hki : k = i
          · subst hki; simp [hm]
          · have hk := congrFun h k
            simpa [Function.update_of_ne hki] using hk
        simp [heq, hne]
    · have hne : m ≠ Function.update n i false := fun h ↦ hm (by simp [h])
      simp [hm, hne]
  · by_cases hm : m i = false
    · have hne : Function.update m i true ≠ n := by
        intro h
        have hi := congrFun h i
        rw [Function.update_self] at hi
        exact hn hi.symm
      simp [hn, hm, fockBasis_ofLp, hne]
    · simp [hn, hm]

lemma create_fockBasis (i : SpinOrbital N) (n : FockConfig N) :
    create i (fockBasis n) =
      if n i = false then jwSign i n • fockBasis (Function.update n i true) else 0 := by
  ext m
  have hinner : ⟪fockBasis m, create i (fockBasis n)⟫_ℂ = (create i (fockBasis n)).ofLp m := by
    simp [fockBasis, EuclideanSpace.inner_single_left]
  rw [← hinner, ← adjoint_annihilate, ContinuousLinearMap.adjoint_inner_right, annihilate_fockBasis]
  by_cases hn : n i = false
  · simp only [hn, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockBasis_ofLp]
    by_cases hm : m i = true
    · simp only [hm, ↓reduceIte, inner_smul_left, inner_fockBasis]
      by_cases heq : m = Function.update n i true
      · subst heq
        have hupd : Function.update (Function.update n i true) i false = n := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hn]
          · simp [Function.update_of_ne hki]
        simp [hupd, jwSign_update_self, starRingEnd_apply, star_jwSign]
      · have hne : n ≠ Function.update m i false := by
          intro h
          apply heq
          ext k
          by_cases hki : k = i
          · subst hki; simp [hm]
          · have hk := congrFun h k
            simpa [Function.update_of_ne hki] using hk.symm
        simp [heq, hne]
    · have hne : m ≠ Function.update n i true := fun h ↦ hm (by simp [h])
      simp [hm, hne]
  · simp only [eq_false hn, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hm : m i = true
    · have hne : n ≠ Function.update m i false := fun h ↦ hn (by simp [h])
      simp [hm, inner_smul_left, inner_fockBasis, hne]
    · simp [hm]

/-- Canonical anticommutation relation: `{â_i, â_j} = 0`. -/
theorem annihilate_anticomm (i j : SpinOrbital N) :
    annihilate i ∘L annihilate j + annihilate j ∘L annihilate i = 0 := by
  refine fockCLM_ext fun n ↦ ?_
  change annihilate i (annihilate j (fockBasis n)) + annihilate j (annihilate i (fockBasis n)) = 0
  rcases eq_or_ne i j with rfl | hij
  · rw [annihilate_fockBasis]
    by_cases hn : n i = true
    · simp [hn, annihilate_fockBasis]
    · simp [hn]
  · have hstep : ∀ (a b : SpinOrbital N), spinOrbitalIdx a < spinOrbitalIdx b →
        annihilate a (annihilate b (fockBasis n)) +
          annihilate b (annihilate a (fockBasis n)) = 0 := by
      intro a b hab
      have hne : a ≠ b := fun h ↦ (lt_irrefl _) (h ▸ hab)
      rw [annihilate_fockBasis b n, annihilate_fockBasis a n]
      by_cases hnb : n b = true <;> by_cases hna : n a = true
      · simp only [hnb, hna, ↓reduceIte, map_smul, annihilate_fockBasis,
          Function.update_of_ne hne, Function.update_of_ne hne.symm]
        have hupd : Function.update (Function.update n b false) a false =
            Function.update (Function.update n a false) b false :=
          Function.update_comm hne.symm _ _ n
        rw [hupd, jwSign_update_of_lt hab n false, jwSign_update_false_of_gt hab hna,
          smul_smul, smul_smul, ← add_smul]
        have hcancel : jwSign b n * jwSign a n + jwSign a n * -jwSign b n = 0 := by ring
        rw [hcancel, zero_smul]
      · simp [hnb, hna, annihilate_fockBasis, Function.update_of_ne hne]
      · simp [hnb, hna, annihilate_fockBasis, Function.update_of_ne hne.symm]
      · simp [hnb, hna]
    rcases lt_or_gt_of_ne (fun h ↦ hij (spinOrbitalIdx_injective h)) with hlt | hgt
    · exact hstep i j hlt
    · rw [add_comm]; exact hstep j i hgt

/-- Canonical anticommutation relation: `{â†_i, â†_j} = 0`. -/
theorem create_anticomm (i j : SpinOrbital N) :
    create i ∘L create j + create j ∘L create i = 0 := by
  have h := congrArg star (annihilate_anticomm j i)
  change star (annihilate j * annihilate i + annihilate i * annihilate j) = star 0 at h
  rw [star_add, star_mul, star_mul, star_annihilate, star_annihilate, star_zero] at h
  exact h

/-- Canonical anticommutation relation: `{â_i, â†_j} = δ_{ij} 1`. -/
theorem annihilate_create_anticomm (i j : SpinOrbital N) :
    annihilate i ∘L create j + create j ∘L annihilate i =
      if i = j then (1 : FockSpace N →L[ℂ] FockSpace N) else 0 := by
  refine fockCLM_ext fun n ↦ ?_
  change annihilate i (create j (fockBasis n)) + create j (annihilate i (fockBasis n)) =
    (if i = j then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) (fockBasis n)
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    change annihilate i (create i (fockBasis n)) + create i (annihilate i (fockBasis n)) =
      fockBasis n
    rw [create_fockBasis, annihilate_fockBasis]
    cases hn : n i
    · simp only [↓reduceIte, Bool.false_eq_true, map_zero, add_zero, map_smul,
        annihilate_fockBasis, Function.update_self, smul_smul]
      have hupd : Function.update (Function.update n i true) i false = n := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hn]
        · simp [Function.update_of_ne hki]
      rw [hupd, jwSign_update_self, jwSign_mul_self, one_smul]
    · simp only [Bool.true_eq_false, ↓reduceIte, map_zero, zero_add, map_smul,
        create_fockBasis, Function.update_self, smul_smul]
      have hupd : Function.update (Function.update n i false) i true = n := by
        ext k; by_cases hki : k = i
        · subst hki; simp [hn]
        · simp [Function.update_of_ne hki]
      rw [hupd, jwSign_update_self, jwSign_mul_self, one_smul]
  · simp only [hij, ↓reduceIte, zero_apply]
    rw [create_fockBasis j n, annihilate_fockBasis i n]
    by_cases hnj : n j = false <;> by_cases hni : n i = true
    · simp only [hnj, hni, ↓reduceIte, map_smul, annihilate_fockBasis, create_fockBasis,
        Function.update_of_ne hij, Function.update_of_ne hij.symm]
      have hupd : Function.update (Function.update n j true) i false =
          Function.update (Function.update n i false) j true :=
        Function.update_comm hij.symm _ _ n
      rw [hupd, smul_smul, smul_smul, ← add_smul]
      rcases lt_or_gt_of_ne (fun h ↦ hij (spinOrbitalIdx_injective h)) with hlt | hgt
      · rw [jwSign_update_of_lt hlt n true, jwSign_update_false_of_gt hlt hni]
        have hc : jwSign j n * jwSign i n + jwSign i n * -jwSign j n = 0 := by ring
        rw [hc, zero_smul]
      · rw [jwSign_update_true_of_gt hgt hnj, jwSign_update_of_lt hgt n false]
        have hc : jwSign j n * -jwSign i n + jwSign i n * jwSign j n = 0 := by ring
        rw [hc, zero_smul]
    · simp [hnj, hni, annihilate_fockBasis, Function.update_of_ne hij]
    · simp [hnj, hni, create_fockBasis, Function.update_of_ne hij.symm]
    · simp [hnj, hni]

/-- Spin-orbital number operator `n̂_i = â†_i â_i`. -/
noncomputable def numOp (i : SpinOrbital N) : FockSpace N →L[ℂ] FockSpace N :=
  create i ∘L annihilate i

lemma numOp_fockBasis (i : SpinOrbital N) (n : FockConfig N) :
    numOp i (fockBasis n) = (if n i = true then (1 : ℂ) else 0) • fockBasis n := by
  unfold numOp
  rw [ContinuousLinearMap.comp_apply, annihilate_fockBasis]
  cases hn : n i
  · simp
  · simp only [↓reduceIte, map_smul, create_fockBasis, Function.update_self, smul_smul]
    have hupd : Function.update (Function.update n i false) i true = n := by
      ext k; by_cases hki : k = i
      · subst hki; simp [hn]
      · simp [Function.update_of_ne hki]
    rw [hupd, jwSign_update_self, jwSign_mul_self]

lemma isSelfAdjoint_numOp (i : SpinOrbital N) : IsSelfAdjoint (numOp i) := by
  unfold numOp
  change IsSelfAdjoint (create i * annihilate i)
  rw [isSelfAdjoint_iff, star_mul, star_annihilate, star_create]

lemma numOp_comp_numOp (i : SpinOrbital N) : numOp i ∘L numOp i = numOp i := by
  refine fockCLM_ext fun n ↦ ?_
  change numOp i (numOp i (fockBasis n)) = numOp i (fockBasis n)
  rw [numOp_fockBasis, map_smul, numOp_fockBasis, smul_smul]
  cases n i <;> simp

lemma commute_numOp (i j : SpinOrbital N) : Commute (numOp i) (numOp j) := by
  rw [Commute, SemiconjBy]
  refine fockCLM_ext fun n ↦ ?_
  change numOp i (numOp j (fockBasis n)) = numOp j (numOp i (fockBasis n))
  simp only [numOp_fockBasis, map_smul, smul_smul, mul_comm]

/-- First Majorana operator `γ̂_{i,0} = â_i + â†_i` (`main.tex:434`). -/
noncomputable def majorana0 (i : SpinOrbital N) : FockSpace N →L[ℂ] FockSpace N :=
  annihilate i + create i

/-- Second Majorana operator `γ̂_{i,1} = i (â†_i - â_i) = -i (â_i - â†_i)` (`main.tex:434`). -/
noncomputable def majorana1 (i : SpinOrbital N) : FockSpace N →L[ℂ] FockSpace N :=
  Complex.I • (create i - annihilate i)

lemma isSelfAdjoint_majorana0 (i : SpinOrbital N) : IsSelfAdjoint (majorana0 i) := by
  unfold majorana0
  rw [isSelfAdjoint_iff, star_add, star_annihilate, star_create, add_comm]

lemma isSelfAdjoint_majorana1 (i : SpinOrbital N) : IsSelfAdjoint (majorana1 i) := by
  unfold majorana1
  rw [isSelfAdjoint_iff, star_smul, star_sub, star_create, star_annihilate,
    Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- Majorana anticommutation relation: `{γ̂_{i,0}, γ̂_{j,0}} = 2 δ_{ij} 1`. -/
theorem majorana0_anticomm (i j : SpinOrbital N) :
    majorana0 i ∘L majorana0 j + majorana0 j ∘L majorana0 i =
      if i = j then (2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0 := by
  unfold majorana0
  have h1 := annihilate_anticomm i j
  have h2 := create_anticomm i j
  have h3 := annihilate_create_anticomm i j
  have h4 := annihilate_create_anticomm j i
  change (annihilate i + create i) * (annihilate j + create j) +
    (annihilate j + create j) * (annihilate i + create i) = _
  have hexp : (annihilate i + create i) * (annihilate j + create j) +
      (annihilate j + create j) * (annihilate i + create i) =
      (annihilate i * annihilate j + annihilate j * annihilate i) +
      (create i * create j + create j * create i) +
      (annihilate i * create j + create j * annihilate i) +
      (annihilate j * create i + create i * annihilate j) := by
    noncomm_ring
  rw [hexp]
  change (annihilate i ∘L annihilate j + annihilate j ∘L annihilate i) +
      (create i ∘L create j + create j ∘L create i) +
      (annihilate i ∘L create j + create j ∘L annihilate i) +
      (annihilate j ∘L create i + create i ∘L annihilate j) = _
  rw [h1, h2, h3, h4]
  by_cases h : i = j
  · subst h
    simp [two_smul]
  · simp [h, Ne.symm h]

/-- Majorana anticommutation relation: `{γ̂_{i,1}, γ̂_{j,1}} = 2 δ_{ij} 1`. -/
theorem majorana1_anticomm (i j : SpinOrbital N) :
    majorana1 i ∘L majorana1 j + majorana1 j ∘L majorana1 i =
      if i = j then (2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) else 0 := by
  unfold majorana1
  have h1 := annihilate_anticomm i j
  have h2 := create_anticomm i j
  have h3 := annihilate_create_anticomm i j
  have h4 := annihilate_create_anticomm j i
  change (Complex.I • (create i - annihilate i)) * (Complex.I • (create j - annihilate j)) +
    (Complex.I • (create j - annihilate j)) * (Complex.I • (create i - annihilate i)) = _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_one_smul,
    ← neg_add]
  have hexp : -((create i - annihilate i) * (create j - annihilate j) +
      (create j - annihilate j) * (create i - annihilate i)) =
      -(create i * create j + create j * create i) -
      (annihilate i * annihilate j + annihilate j * annihilate i) +
      (annihilate i * create j + create j * annihilate i) +
      (annihilate j * create i + create i * annihilate j) := by
    noncomm_ring
  rw [hexp]
  change -(create i ∘L create j + create j ∘L create i) -
      (annihilate i ∘L annihilate j + annihilate j ∘L annihilate i) +
      (annihilate i ∘L create j + create j ∘L annihilate i) +
      (annihilate j ∘L create i + create i ∘L annihilate j) = _
  rw [h1, h2, h3, h4]
  by_cases h : i = j
  · subst h
    simp [two_smul]
  · simp [h, Ne.symm h]

/-- Majorana cross-anticommutation: `{γ̂_{i,0}, γ̂_{j,1}} = 0` for all `i, j`. -/
theorem majorana0_majorana1_anticomm (i j : SpinOrbital N) :
    majorana0 i ∘L majorana1 j + majorana1 j ∘L majorana0 i = 0 := by
  unfold majorana0 majorana1
  have h1 := annihilate_anticomm i j
  have h2 := create_anticomm i j
  have h3 := annihilate_create_anticomm i j
  have h4 := annihilate_create_anticomm j i
  change (annihilate i + create i) * (Complex.I • (create j - annihilate j)) +
    (Complex.I • (create j - annihilate j)) * (annihilate i + create i) = 0
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
  have hexp : (annihilate i + create i) * (create j - annihilate j) +
      (create j - annihilate j) * (annihilate i + create i) =
      (annihilate i * create j + create j * annihilate i) -
      (annihilate j * create i + create i * annihilate j) +
      (create i * create j + create j * create i) -
      (annihilate i * annihilate j + annihilate j * annihilate i) := by
    noncomm_ring
  rw [hexp]
  change Complex.I • ((annihilate i ∘L create j + create j ∘L annihilate i) -
      (annihilate j ∘L create i + create i ∘L annihilate j) +
      (create i ∘L create j + create j ∘L create i) -
      (annihilate i ∘L annihilate j + annihilate j ∘L annihilate i)) = 0
  rw [h1, h2, h3, h4]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma majorana0_sq (i : SpinOrbital N) : majorana0 i ∘L majorana0 i = 1 := by
  have h := majorana0_anticomm i i
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (majorana0 i ∘L majorana0 i) =
      (2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    rw [two_smul]
    exact h
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma majorana1_sq (i : SpinOrbital N) : majorana1 i ∘L majorana1 i = 1 := by
  have h := majorana1_anticomm i i
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (majorana1 i ∘L majorana1 i) =
      (2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
    rw [two_smul]
    exact h
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

lemma majorana0_mem_unitary (i : SpinOrbital N) :
    majorana0 i ∈ unitary (FockSpace N →L[ℂ] FockSpace N) := by
  rw [Unitary.mem_iff, (isSelfAdjoint_majorana0 i).star_eq]
  exact ⟨majorana0_sq i, majorana0_sq i⟩

lemma majorana1_mem_unitary (i : SpinOrbital N) :
    majorana1 i ∈ unitary (FockSpace N →L[ℂ] FockSpace N) := by
  rw [Unitary.mem_iff, (isSelfAdjoint_majorana1 i).star_eq]
  exact ⟨majorana1_sq i, majorana1_sq i⟩

/-- Exact algebraic identity expanding `(i / 2) γ̂_{i,0} γ̂_{j,1}` into fermionic creation and
annihilation operators. -/
theorem majorana_pair_eq (i j : SpinOrbital N) :
    (Complex.I / 2 : ℂ) • (majorana0 i ∘L majorana1 j) =
      (1 / 2 : ℂ) • (create i ∘L annihilate j + create j ∘L annihilate i -
        (if i = j then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) +
        annihilate i ∘L annihilate j - create i ∘L create j) := by
  unfold majorana0 majorana1
  change (Complex.I / 2 : ℂ) • ((annihilate i + create i) *
      (Complex.I • (create j - annihilate j))) = _
  rw [mul_smul_comm, smul_smul]
  have hcoeff : Complex.I / 2 * Complex.I = -(1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring
  rw [hcoeff, neg_smul]
  have hcar : annihilate i * create j =
      (if i = j then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) - create j * annihilate i :=
    eq_sub_of_add_eq (annihilate_create_anticomm i j)
  have hexp : -((annihilate i + create i) * (create j - annihilate j)) =
      create i * annihilate j - annihilate i * create j +
      annihilate i * annihilate j - create i * create j := by
    noncomm_ring
  rw [← smul_neg, hexp, hcar]
  congr 1
  change create i * annihilate j -
      ((if i = j then 1 else 0) - create j * annihilate i) +
      annihilate i * annihilate j - create i * create j =
    create i * annihilate j + create j * annihilate i -
      (if i = j then 1 else 0) + annihilate i * annihilate j - create i * create j
  abel

/-- Diagonal Majorana pair identity: `(i / 2) γ̂_{i,0} γ̂_{i,1} = n̂_i - (1 / 2) 1`. -/
theorem majorana_pair_diag (i : SpinOrbital N) :
    (Complex.I / 2 : ℂ) • (majorana0 i ∘L majorana1 i) =
      numOp i - (1 / 2 : ℂ) • (1 : FockSpace N →L[ℂ] FockSpace N) := by
  rw [majorana_pair_eq i i]
  have ha0 : annihilate i ∘L annihilate i = 0 := by
    have h := annihilate_anticomm i i
    have h2 : (2 : ℂ) • (annihilate i ∘L annihilate i) = 0 := by rwa [two_smul]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)
  have hc0 : create i ∘L create i = 0 := by
    have h := create_anticomm i i
    have h2 : (2 : ℂ) • (create i ∘L create i) = 0 := by rwa [two_smul]
    exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using h2)
  simp only [↓reduceIte, ha0, hc0, add_zero, sub_zero]
  unfold numOp
  have h2 : create i ∘L annihilate i + create i ∘L annihilate i =
      (2 : ℂ) • (create i ∘L annihilate i) := (two_smul ℂ _).symm
  rw [h2, smul_sub, smul_smul]
  norm_num

end JordanWigner

section SymmetriesAndExcitations

variable {N : ℕ}

/-- Spin-free one-body excitation operator `E_{pq} = ∑_σ â†_{pσ} â_{qσ}`. -/
noncomputable def excitation (p q : Fin N) : FockSpace N →L[ℂ] FockSpace N :=
  ∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)

lemma excitation_eq_sum (p q : Fin N) :
    excitation p q = ∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ) := by rfl

lemma excitation_eq (p q : Fin N) :
    excitation p q = create (p, Spin.alpha) ∘L annihilate (q, Spin.alpha) +
      create (p, Spin.beta) ∘L annihilate (q, Spin.beta) :=
  Spin.sum_univ _

lemma star_excitation (p q : Fin N) : star (excitation p q) = excitation q p := by
  unfold excitation
  rw [star_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change star (create (p, σ) * annihilate (q, σ)) = create (q, σ) * annihilate (p, σ)
  rw [star_mul, star_annihilate, star_create]

/-- Fundamental two-body reduction identity:
`∑_{σ,τ} â†_{pσ} â†_{rτ} â_{sτ} â_{qσ} = E_{pq} E_{rs} - δ_{qr} E_{ps}`. -/
theorem twoBodyExcitation_eq (p q r s : Fin N) :
    ∑ σ : Spin, ∑ τ : Spin,
        create (p, σ) ∘L create (r, τ) ∘L annihilate (s, τ) ∘L annihilate (q, σ) =
      excitation p q ∘L excitation r s - if q = r then excitation p s else 0 := by
  unfold excitation
  change _ = (∑ σ : Spin, create (p, σ) * annihilate (q, σ)) *
      (∑ τ : Spin, create (r, τ) * annihilate (s, τ)) - _
  rw [Finset.sum_mul_sum]
  have hterm : ∀ σ τ : Spin,
      create (p, σ) * annihilate (q, σ) * (create (r, τ) * annihilate (s, τ)) =
        create (p, σ) * create (r, τ) * annihilate (s, τ) * annihilate (q, σ) +
        (if (q, σ) = (r, τ) then create (p, σ) * annihilate (s, τ) else 0) := by
    intro σ τ
    have hcar1 : annihilate (q, σ) * create (r, τ) =
        (if (q, σ) = (r, τ) then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) -
          create (r, τ) * annihilate (q, σ) :=
      eq_sub_of_add_eq (annihilate_create_anticomm (q, σ) (r, τ))
    have hcar2 : annihilate (q, σ) * annihilate (s, τ) =
        -(annihilate (s, τ) * annihilate (q, σ)) :=
      eq_neg_of_add_eq_zero_left (annihilate_anticomm (q, σ) (s, τ))
    calc create (p, σ) * annihilate (q, σ) * (create (r, τ) * annihilate (s, τ))
        = create (p, σ) * (annihilate (q, σ) * create (r, τ)) * annihilate (s, τ) := by
            noncomm_ring
      _ = create (p, σ) * ((if (q, σ) = (r, τ) then 1 else 0) -
            create (r, τ) * annihilate (q, σ)) * annihilate (s, τ) := by rw [hcar1]
      _ = (if (q, σ) = (r, τ) then create (p, σ) * annihilate (s, τ) else 0) -
            create (p, σ) * create (r, τ) * (annihilate (q, σ) * annihilate (s, τ)) := by
            split_ifs <;> noncomm_ring
      _ = (if (q, σ) = (r, τ) then create (p, σ) * annihilate (s, τ) else 0) +
            create (p, σ) * create (r, τ) * annihilate (s, τ) * annihilate (q, σ) := by
            rw [hcar2]; noncomm_ring
      _ = _ := add_comm _ _
  have hsum :
      ∑ σ : Spin, ∑ τ : Spin,
          create (p, σ) * annihilate (q, σ) * (create (r, τ) * annihilate (s, τ)) =
        (∑ σ : Spin, ∑ τ : Spin,
          create (p, σ) * create (r, τ) * annihilate (s, τ) * annihilate (q, σ)) +
        (if q = r then ∑ σ : Spin, create (p, σ) * annihilate (s, σ) else 0) := by
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    by_cases hqr : q = r
    · subst hqr
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp
    · simp only [hqr, ↓reduceIte, Prod.mk.injEq, false_and]
      simp
  rw [hsum]
  change _ = _ + (if q = r then ∑ σ : Spin, create (p, σ) ∘L annihilate (s, σ) else 0) -
    (if q = r then ∑ σ : Spin, create (p, σ) ∘L annihilate (s, σ) else 0)
  rw [add_sub_cancel_right]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rfl

/-- Spin-up particle number operator `N̂_α = ∑_p â†_{p,α} â_{p,α}`. -/
noncomputable def alphaNumOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  ∑ p : Fin N, numOp (p, Spin.alpha)

/-- Spin-down particle number operator `N̂_β = ∑_p â†_{p,β} â_{p,β}`. -/
noncomputable def betaNumOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  ∑ p : Fin N, numOp (p, Spin.beta)

/-- Total particle number operator `N̂ = N̂_α + N̂_β` (`main.tex:252`, Eq. (18)). -/
noncomputable def totalNumOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  alphaNumOp N + betaNumOp N

lemma totalNumOp_eq (N : ℕ) : totalNumOp N = alphaNumOp N + betaNumOp N := by rfl

/-- Spin-projection operator `Ŝ_z = (1 / 2)(N̂_α - N̂_β)` (`main.tex:253`, Eq. (19)). -/
noncomputable def spinZOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  (1 / 2 : ℂ) • (alphaNumOp N - betaNumOp N)

lemma spinZOp_eq (N : ℕ) :
    spinZOp N = (1 / 2 : ℂ) • (alphaNumOp N - betaNumOp N) := by rfl

/-- Spin raising operator `Ŝ_+ = ∑_p â†_{p,α} â_{p,β}` (`main.tex:256`). -/
noncomputable def spinPlusOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  ∑ p : Fin N, create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)

lemma spinPlusOp_eq (N : ℕ) :
    spinPlusOp N = ∑ p : Fin N, create (p, Spin.alpha) ∘L annihilate (p, Spin.beta) := by rfl

/-- Spin lowering operator `Ŝ_- = (Ŝ_+)† = ∑_p â†_{p,β} â_{p,α}` (`main.tex:256`). -/
noncomputable def spinMinusOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  star (spinPlusOp N)

lemma spinMinusOp_eq (N : ℕ) :
    spinMinusOp N = ∑ p : Fin N, create (p, Spin.beta) ∘L annihilate (p, Spin.alpha) := by
  unfold spinMinusOp spinPlusOp
  rw [star_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change star (create (p, Spin.alpha) * annihilate (p, Spin.beta)) =
    create (p, Spin.beta) * annihilate (p, Spin.alpha)
  rw [star_mul, star_annihilate, star_create]

/-- Total spin squared operator `Ŝ² = Ŝ_+ Ŝ_- + Ŝ_z (Ŝ_z - 1)` (`main.tex:254`, Eq. (20)). -/
noncomputable def spinSqOp (N : ℕ) : FockSpace N →L[ℂ] FockSpace N :=
  spinPlusOp N ∘L spinMinusOp N + spinZOp N ∘L (spinZOp N - 1)

/-- Number of occupied spin-`α` orbitals in configuration `n`. -/
def alphaCount (n : FockConfig N) : ℕ :=
  (Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true).card

lemma alphaCount_eq (n : FockConfig N) :
    alphaCount n = (Finset.univ.filter fun p : Fin N ↦ n (p, Spin.alpha) = true).card := by rfl

/-- Number of occupied spin-`β` orbitals in configuration `n`. -/
def betaCount (n : FockConfig N) : ℕ :=
  (Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true).card

lemma betaCount_eq (n : FockConfig N) :
    betaCount n = (Finset.univ.filter fun p : Fin N ↦ n (p, Spin.beta) = true).card := by rfl

lemma alphaCount_le (n : FockConfig N) : alphaCount n ≤ N := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin N))
    (fun p ↦ n (p, Spin.alpha) = true)
  simpa [alphaCount, Fintype.card_fin] using h

lemma betaCount_le (n : FockConfig N) : betaCount n ≤ N := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin N))
    (fun p ↦ n (p, Spin.beta) = true)
  simpa [betaCount, Fintype.card_fin] using h

lemma alphaNumOp_fockBasis (n : FockConfig N) :
    alphaNumOp N (fockBasis n) = (alphaCount n : ℂ) • fockBasis n := by
  unfold alphaNumOp alphaCount
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [numOp_fockBasis, ← Finset.sum_smul]
  congr 1
  simp [Finset.sum_boole]

lemma betaNumOp_fockBasis (n : FockConfig N) :
    betaNumOp N (fockBasis n) = (betaCount n : ℂ) • fockBasis n := by
  unfold betaNumOp betaCount
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [numOp_fockBasis, ← Finset.sum_smul]
  congr 1
  simp [Finset.sum_boole]

lemma totalNumOp_fockBasis (n : FockConfig N) :
    totalNumOp N (fockBasis n) = ((alphaCount n + betaCount n : ℕ) : ℂ) • fockBasis n := by
  unfold totalNumOp
  change alphaNumOp N (fockBasis n) + betaNumOp N (fockBasis n) = _
  rw [alphaNumOp_fockBasis, betaNumOp_fockBasis, ← add_smul, Nat.cast_add]

lemma spinZOp_fockBasis (n : FockConfig N) :
    spinZOp N (fockBasis n) =
      (((alphaCount n : ℂ) - (betaCount n : ℂ)) / 2) • fockBasis n := by
  unfold spinZOp
  change (1 / 2 : ℂ) • (alphaNumOp N (fockBasis n) - betaNumOp N (fockBasis n)) = _
  rw [alphaNumOp_fockBasis, betaNumOp_fockBasis, ← sub_smul, smul_smul]
  congr 1
  ring

lemma isSelfAdjoint_alphaNumOp (N : ℕ) : IsSelfAdjoint (alphaNumOp N) :=
  isSelfAdjoint_sum Finset.univ fun p _ ↦ isSelfAdjoint_numOp (p, Spin.alpha)

lemma isSelfAdjoint_betaNumOp (N : ℕ) : IsSelfAdjoint (betaNumOp N) :=
  isSelfAdjoint_sum Finset.univ fun p _ ↦ isSelfAdjoint_numOp (p, Spin.beta)

lemma isSelfAdjoint_totalNumOp (N : ℕ) : IsSelfAdjoint (totalNumOp N) :=
  (isSelfAdjoint_alphaNumOp N).add (isSelfAdjoint_betaNumOp N)

lemma isSelfAdjoint_spinZOp (N : ℕ) : IsSelfAdjoint (spinZOp N) := by
  unfold spinZOp
  rw [isSelfAdjoint_iff, star_smul, ((isSelfAdjoint_alphaNumOp N).sub
    (isSelfAdjoint_betaNumOp N)).star_eq]
  simp

/-- Commutator of a one-body bilinear `â†_a â_b` with `â†_c â_d`:
`[â†_a â_b, â†_c â_d] = δ_{bc} â†_a â_d - δ_{ad} â†_c â_b`. -/
lemma bilinear_comm (a b c d : SpinOrbital N) :
    (create a ∘L annihilate b) * (create c ∘L annihilate d) -
      (create c ∘L annihilate d) * (create a ∘L annihilate b) =
      (if b = c then create a ∘L annihilate d else 0) -
      (if d = a then create c ∘L annihilate b else 0) := by
  have hbc : annihilate b * create c =
      (if b = c then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) - create c * annihilate b :=
    eq_sub_of_add_eq (annihilate_create_anticomm b c)
  have hda : annihilate d * create a =
      (if d = a then (1 : FockSpace N →L[ℂ] FockSpace N) else 0) - create a * annihilate d :=
    eq_sub_of_add_eq (annihilate_create_anticomm d a)
  have hac : create a * create c = -(create c * create a) :=
    eq_neg_of_add_eq_zero_left (create_anticomm a c)
  have hbd : annihilate b * annihilate d = -(annihilate d * annihilate b) :=
    eq_neg_of_add_eq_zero_left (annihilate_anticomm b d)
  change (create a * annihilate b) * (create c * annihilate d) -
    (create c * annihilate d) * (create a * annihilate b) = _
  have h1 : (create a * annihilate b) * (create c * annihilate d) =
      (if b = c then create a * annihilate d else 0) -
        create a * create c * (annihilate b * annihilate d) := by
    calc create a * annihilate b * (create c * annihilate d)
        = create a * (annihilate b * create c) * annihilate d := by noncomm_ring
      _ = create a * ((if b = c then 1 else 0) - create c * annihilate b) * annihilate d := by
            rw [hbc]
      _ = _ := by split_ifs <;> noncomm_ring
  have h2 : (create c * annihilate d) * (create a * annihilate b) =
      (if d = a then create c * annihilate b else 0) -
        create c * create a * (annihilate d * annihilate b) := by
    calc create c * annihilate d * (create a * annihilate b)
        = create c * (annihilate d * create a) * annihilate b := by noncomm_ring
      _ = create c * ((if d = a then 1 else 0) - create a * annihilate d) * annihilate b := by
            rw [hda]
      _ = _ := by split_ifs <;> noncomm_ring
  rw [h1, h2, hac, hbd]
  noncomm_ring

/-- Fundamental `su(2)` commutator: `[Ŝ_+, Ŝ_-] = 2 Ŝ_z`. -/
theorem spinPlus_spinMinus_comm (N : ℕ) :
    spinPlusOp N ∘L spinMinusOp N - spinMinusOp N ∘L spinPlusOp N = (2 : ℂ) • spinZOp N := by
  rw [spinMinusOp_eq]
  unfold spinPlusOp
  change (∑ p : Fin N, create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) *
      (∑ q : Fin N, create (q, Spin.beta) ∘L annihilate (q, Spin.alpha)) -
    (∑ q : Fin N, create (q, Spin.beta) ∘L annihilate (q, Spin.alpha)) *
      (∑ p : Fin N, create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) = _
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hsub : ∀ p : Fin N,
      (∑ q : Fin N, (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) *
          (create (q, Spin.beta) ∘L annihilate (q, Spin.alpha))) -
      (∑ q : Fin N, (create (q, Spin.beta) ∘L annihilate (q, Spin.alpha)) *
          (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta))) =
        numOp (p, Spin.alpha) - numOp (p, Spin.beta) := by
    intro p
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ q : Fin N,
        (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) *
          (create (q, Spin.beta) ∘L annihilate (q, Spin.alpha)) -
        (create (q, Spin.beta) ∘L annihilate (q, Spin.alpha)) *
          (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) =
        (if p = q then numOp (p, Spin.alpha) else 0) -
          (if q = p then numOp (p, Spin.beta) else 0) := by
      intro q
      have hb := bilinear_comm (p, Spin.alpha) (p, Spin.beta) (q, Spin.beta) (q, Spin.alpha)
      by_cases hpq : p = q
      · subst hpq; simpa [numOp] using hb
      · simp only [hpq, Ne.symm hpq, ↓reduceIte, sub_self]
        simpa [Prod.mk.injEq, hpq, Ne.symm hpq] using hb
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  simp_rw [hsub, Finset.sum_sub_distrib]
  unfold spinZOp alphaNumOp betaNumOp
  rw [smul_smul]
  norm_num

/-- Equivalent Casimir form: `Ŝ² = Ŝ_- Ŝ_+ + Ŝ_z (Ŝ_z + 1)` (used for ROHF eigenstates). -/
theorem spinSqOp_eq_minus_plus (N : ℕ) :
    spinSqOp N = spinMinusOp N ∘L spinPlusOp N + spinZOp N ∘L (spinZOp N + 1) := by
  unfold spinSqOp
  have hcomm := spinPlus_spinMinus_comm N
  change spinPlusOp N * spinMinusOp N + spinZOp N * (spinZOp N - 1) =
    spinMinusOp N * spinPlusOp N + spinZOp N * (spinZOp N + 1)
  have hpm : spinPlusOp N * spinMinusOp N =
      spinMinusOp N * spinPlusOp N + (2 : ℂ) • spinZOp N :=
    eq_add_of_sub_eq' hcomm
  rw [hpm, mul_sub, mul_add, mul_one, two_smul]
  abel

lemma isSelfAdjoint_spinSqOp (N : ℕ) : IsSelfAdjoint (spinSqOp N) := by
  unfold spinSqOp
  have hpm : IsSelfAdjoint (spinPlusOp N ∘L spinMinusOp N) := by
    change IsSelfAdjoint (spinPlusOp N * star (spinPlusOp N))
    rw [isSelfAdjoint_iff, star_mul, star_star]
  have hz := isSelfAdjoint_spinZOp N
  have hz2 : IsSelfAdjoint (spinZOp N ∘L (spinZOp N - 1)) := by
    change IsSelfAdjoint (spinZOp N * (spinZOp N - 1))
    rw [isSelfAdjoint_iff, star_mul, star_sub, star_one, hz.star_eq]
    noncomm_ring
  exact hpm.add hz2

/-- `[E_{pq}, N̂_α] = 0`. -/
theorem commute_excitation_alphaNumOp (p q : Fin N) :
    Commute (excitation p q) (alphaNumOp N) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  unfold excitation alphaNumOp
  change (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) *
      (∑ r : Fin N, numOp (r, Spin.alpha)) -
    (∑ r : Fin N, numOp (r, Spin.alpha)) *
      (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) = 0
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin N,
      (create (p, σ) ∘L annihilate (q, σ)) * numOp (r, Spin.alpha) -
        numOp (r, Spin.alpha) * (create (p, σ) ∘L annihilate (q, σ)) =
      (if (q, σ) = (r, Spin.alpha) then create (p, σ) ∘L annihilate (r, Spin.alpha) else 0) -
      (if (r, Spin.alpha) = (p, σ) then create (r, Spin.alpha) ∘L annihilate (q, σ) else 0) :=
    fun r ↦ bilinear_comm (p, σ) (q, σ) (r, Spin.alpha) (r, Spin.alpha)
  simp_rw [hterm, Finset.sum_sub_distrib]
  cases σ
  · simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq]

/-- `[E_{pq}, N̂_β] = 0`. -/
theorem commute_excitation_betaNumOp (p q : Fin N) :
    Commute (excitation p q) (betaNumOp N) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  unfold excitation betaNumOp
  change (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) *
      (∑ r : Fin N, numOp (r, Spin.beta)) -
    (∑ r : Fin N, numOp (r, Spin.beta)) *
      (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) = 0
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin N,
      (create (p, σ) ∘L annihilate (q, σ)) * numOp (r, Spin.beta) -
        numOp (r, Spin.beta) * (create (p, σ) ∘L annihilate (q, σ)) =
      (if (q, σ) = (r, Spin.beta) then create (p, σ) ∘L annihilate (r, Spin.beta) else 0) -
      (if (r, Spin.beta) = (p, σ) then create (r, Spin.beta) ∘L annihilate (q, σ) else 0) :=
    fun r ↦ bilinear_comm (p, σ) (q, σ) (r, Spin.beta) (r, Spin.beta)
  simp_rw [hterm, Finset.sum_sub_distrib]
  cases σ
  · simp [Prod.mk.injEq]
  · simp [Prod.mk.injEq]

/-- `[E_{pq}, N̂] = 0`. -/
theorem commute_excitation_totalNumOp (p q : Fin N) :
    Commute (excitation p q) (totalNumOp N) :=
  (commute_excitation_alphaNumOp p q).add_right (commute_excitation_betaNumOp p q)

/-- `[E_{pq}, Ŝ_z] = 0`. -/
theorem commute_excitation_spinZOp (p q : Fin N) :
    Commute (excitation p q) (spinZOp N) :=
  ((commute_excitation_alphaNumOp p q).sub_right (commute_excitation_betaNumOp p q)).smul_right _

/-- `[E_{pq}, Ŝ_+] = 0`. -/
theorem commute_excitation_spinPlusOp (p q : Fin N) :
    Commute (excitation p q) (spinPlusOp N) := by
  rw [Commute, SemiconjBy, ← sub_eq_zero]
  unfold excitation spinPlusOp
  change (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) *
      (∑ r : Fin N, create (r, Spin.alpha) ∘L annihilate (r, Spin.beta)) -
    (∑ r : Fin N, create (r, Spin.alpha) ∘L annihilate (r, Spin.beta)) *
      (∑ σ : Spin, create (p, σ) ∘L annihilate (q, σ)) = 0
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Spin, ∀ r : Fin N,
      (create (p, σ) ∘L annihilate (q, σ)) *
        (create (r, Spin.alpha) ∘L annihilate (r, Spin.beta)) -
      (create (r, Spin.alpha) ∘L annihilate (r, Spin.beta)) *
        (create (p, σ) ∘L annihilate (q, σ)) =
      (if (q, σ) = (r, Spin.alpha) then create (p, σ) ∘L annihilate (r, Spin.beta) else 0) -
      (if (r, Spin.beta) = (p, σ) then create (r, Spin.alpha) ∘L annihilate (q, σ) else 0) :=
    fun σ r ↦ bilinear_comm (p, σ) (q, σ) (r, Spin.alpha) (r, Spin.beta)
  have hinner : ∀ σ : Spin,
      (∑ r : Fin N, (create (p, σ) ∘L annihilate (q, σ)) *
          (create (r, Spin.alpha) ∘L annihilate (r, Spin.beta))) -
      (∑ r : Fin N, (create (r, Spin.alpha) ∘L annihilate (r, Spin.beta)) *
          (create (p, σ) ∘L annihilate (q, σ))) =
      if σ = Spin.alpha then create (p, Spin.alpha) ∘L annihilate (q, Spin.beta)
        else -(create (p, Spin.alpha) ∘L annihilate (q, Spin.beta)) := by
    intro σ
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm, Finset.sum_sub_distrib]
    cases σ <;> simp [Prod.mk.injEq]
  simp_rw [hinner, Spin.sum_univ]
  simp

/-- `[E_{pq}, Ŝ_-] = 0`. -/
theorem commute_excitation_spinMinusOp (p q : Fin N) :
    Commute (excitation p q) (spinMinusOp N) := by
  have h := congrArg star (commute_excitation_spinPlusOp q p).eq
  rw [star_mul, star_mul, star_excitation] at h
  exact h.symm

/-- `[E_{pq}, Ŝ²] = 0`. -/
theorem commute_excitation_spinSqOp (p q : Fin N) :
    Commute (excitation p q) (spinSqOp N) := by
  unfold spinSqOp
  refine ((commute_excitation_spinPlusOp p q).mul_right
    (commute_excitation_spinMinusOp p q)).add_right ?_
  have hz := commute_excitation_spinZOp p q
  exact hz.mul_right (hz.sub_right (Commute.one_right _))

/-- Mutual commutation of the electronic structure symmetries `(N̂, Ŝ_z, Ŝ²)`
(`main.tex:122, 251`). -/
theorem symmetries_pairwise_commute (N : ℕ) :
    Commute (totalNumOp N) (spinZOp N) ∧
    Commute (totalNumOp N) (spinSqOp N) ∧
    Commute (spinZOp N) (spinSqOp N) := by
  have hab : Commute (alphaNumOp N) (betaNumOp N) := by
    unfold alphaNumOp betaNumOp
    refine Commute.sum_left _ _ _ fun p _ ↦ Commute.sum_right _ _ _ fun q _ ↦ commute_numOp _ _
  have hNZ : Commute (totalNumOp N) (spinZOp N) := by
    unfold totalNumOp spinZOp
    exact (((Commute.refl _).add_left hab.symm).sub_right
      (hab.add_left (Commute.refl _))).smul_right _
  have hN_eq : totalNumOp N = ∑ p : Fin N, excitation p p := by
    unfold totalNumOp alphaNumOp betaNumOp
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [excitation_eq]; rfl
  have hNS2 : Commute (totalNumOp N) (spinSqOp N) := by
    rw [hN_eq]
    exact Commute.sum_left _ _ _ fun p _ ↦ commute_excitation_spinSqOp p p
  have hZS2 : Commute (spinZOp N) (spinSqOp N) := by
    have hZplus : spinZOp N * spinPlusOp N - spinPlusOp N * spinZOp N = spinPlusOp N := by
      have h1 : ∀ p : Fin N,
          alphaNumOp N * (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) -
            (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) * alphaNumOp N =
            create (p, Spin.alpha) ∘L annihilate (p, Spin.beta) := by
        intro p
        unfold alphaNumOp
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hterm : ∀ r : Fin N,
            numOp (r, Spin.alpha) * (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) -
              (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) * numOp (r, Spin.alpha) =
            if r = p then create (p, Spin.alpha) ∘L annihilate (p, Spin.beta) else 0 := by
          intro r
          have hb := bilinear_comm (r, Spin.alpha) (r, Spin.alpha) (p, Spin.alpha) (p, Spin.beta)
          by_cases hrp : r = p
          · subst hrp; simpa [numOp] using hb
          · simp only [hrp, ↓reduceIte]
            simpa [numOp, Prod.mk.injEq, hrp] using hb
        simp [hterm]
      have h2 : ∀ p : Fin N,
          betaNumOp N * (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) -
            (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) * betaNumOp N =
            -(create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) := by
        intro p
        unfold betaNumOp
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hterm : ∀ r : Fin N,
            numOp (r, Spin.beta) * (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) -
              (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) * numOp (r, Spin.beta) =
            if p = r then -(create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) else 0 := by
          intro r
          have hb := bilinear_comm (r, Spin.beta) (r, Spin.beta) (p, Spin.alpha) (p, Spin.beta)
          by_cases hpr : p = r
          · subst hpr; simpa [numOp] using hb
          · simp only [hpr, ↓reduceIte]
            simpa [numOp, Prod.mk.injEq, hpr] using hb
        simp [hterm]
      unfold spinZOp spinPlusOp
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      have hterm : ∀ p : Fin N,
          (alphaNumOp N - betaNumOp N) * (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) -
            (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) *
              (alphaNumOp N - betaNumOp N) =
            (2 : ℂ) • (create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)) := by
        intro p
        set NA := alphaNumOp N
        set NB := betaNumOp N
        set E := create (p, Spin.alpha) ∘L annihilate (p, Spin.beta)
        have ha : NA * E - E * NA = E := h1 p
        have hb : NB * E - E * NB = -E := h2 p
        calc (NA - NB) * E - E * (NA - NB)
            = (NA * E - E * NA) - (NB * E - E * NB) := by noncomm_ring
          _ = E - -E := by rw [ha, hb]
          _ = (2 : ℂ) • E := by rw [sub_neg_eq_add, two_smul]
      simp_rw [hterm, ← Finset.smul_sum, smul_smul]
      norm_num
    set Z := spinZOp N
    set Sp := spinPlusOp N
    set Sm := spinMinusOp N
    have hZminus : Z * Sm - Sm * Z = -Sm := by
      have h := congrArg star hZplus
      rw [star_sub, star_mul, star_mul, (isSelfAdjoint_spinZOp N).star_eq] at h
      have h' : Sm * Z - Z * Sm = Sm := h
      calc Z * Sm - Sm * Z = -(Sm * Z - Z * Sm) := by abel
        _ = -Sm := by rw [h']
    have hZpm : Commute Z (Sp * Sm) := by
      rw [Commute, SemiconjBy, ← sub_eq_zero]
      have hp : Z * Sp = Sp * Z + Sp := eq_add_of_sub_eq' hZplus
      have hm : Z * Sm = Sm * Z - Sm := by
        calc Z * Sm = Sm * Z + (Z * Sm - Sm * Z) := by abel
          _ = Sm * Z - Sm := by rw [hZminus, sub_eq_add_neg]
      calc Z * (Sp * Sm) - Sp * Sm * Z
          = (Z * Sp) * Sm - Sp * Sm * Z := by noncomm_ring
        _ = (Sp * Z + Sp) * Sm - Sp * Sm * Z := by rw [hp]
        _ = Sp * (Z * Sm) + Sp * Sm - Sp * Sm * Z := by noncomm_ring
        _ = Sp * (Sm * Z - Sm) + Sp * Sm - Sp * Sm * Z := by rw [hm]
        _ = 0 := by noncomm_ring
    unfold spinSqOp
    exact hZpm.add_right
      ((Commute.refl Z).mul_right ((Commute.refl Z).sub_right (Commute.one_right Z)))
  exact ⟨hNZ, hNS2, hZS2⟩

end SymmetriesAndExcitations

section SpinNumberSectors

variable {N : ℕ}

/-- The reference Slater determinant configuration with `η_α` spin-up and `η_β` spin-down electrons
occupying the lowest spatial orbitals `0..η_α-1` and `0..η_β-1` (`main.tex:282-288`). -/
def slaterConfig (N : ℕ) (ηα ηβ : Fin (N + 1)) : FockConfig N :=
  fun ⟨p, σ⟩ ↦ match σ with
  | .alpha => decide (p.1 < ηα.1)
  | .beta => decide (p.1 < ηβ.1)

/-- The reference Slater determinant state `|Φ_{η_α, η_β}⟩` in `FockSpace N`. -/
noncomputable def slaterDet (N : ℕ) (ηα ηβ : Fin (N + 1)) : FockSpace N :=
  fockBasis (slaterConfig N ηα ηβ)

lemma slaterConfig_alpha (ηα ηβ : Fin (N + 1)) (p : Fin N) :
    slaterConfig N ηα ηβ (p, Spin.alpha) = decide (p.1 < ηα.1) := by rfl

lemma slaterConfig_beta (ηα ηβ : Fin (N + 1)) (p : Fin N) :
    slaterConfig N ηα ηβ (p, Spin.beta) = decide (p.1 < ηβ.1) := by rfl

lemma slaterDet_eq (N : ℕ) (ηα ηβ : Fin (N + 1)) :
    slaterDet N ηα ηβ = fockBasis (slaterConfig N ηα ηβ) := by rfl

lemma norm_slaterDet (N : ℕ) (ηα ηβ : Fin (N + 1)) : ‖slaterDet N ηα ηβ‖ = 1 :=
  norm_fockBasis (slaterConfig N ηα ηβ)

lemma alphaCount_slaterConfig (ηα ηβ : Fin (N + 1)) :
    alphaCount (slaterConfig N ηα ηβ) = ηα.1 := by
  unfold alphaCount slaterConfig
  have hbij : (Finset.univ.filter fun p : Fin N ↦ decide (p.1 < ηα.1) = true).card =
      (Finset.range ηα.1).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
      exact Finset.mem_range.mpr hp
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

lemma betaCount_slaterConfig (ηα ηβ : Fin (N + 1)) :
    betaCount (slaterConfig N ηα ηβ) = ηβ.1 := by
  unfold betaCount slaterConfig
  have hbij : (Finset.univ.filter fun p : Fin N ↦ decide (p.1 < ηβ.1) = true).card =
      (Finset.range ηβ.1).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hp
      exact Finset.mem_range.mpr hp
    · intro p₁ _ p₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hbij, Finset.card_range]

/-- The symmetry sector `H_{(η_α, η_β)}` of states with `η_α` spin-up and `η_β` spin-down
electrons. -/
def spinNumberSector (N : ℕ) (μ : Fin (N + 1) × Fin (N + 1)) : Submodule ℂ (FockSpace N) where
  carrier := {x | ∀ n : FockConfig N,
    (alphaCount n ≠ μ.1.1 ∨ betaCount n ≠ μ.2.1) → x.ofLp n = 0}
  add_mem' := fun {a b} ha hb n hn ↦ by simp [ha n hn, hb n hn]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c {x} hx n hn ↦ by simp [hx n hn]

lemma fockBasis_mem_spinNumberSector (n : FockConfig N) (μ : Fin (N + 1) × Fin (N + 1))
    (hα : alphaCount n = μ.1.1) (hβ : betaCount n = μ.2.1) :
    fockBasis n ∈ spinNumberSector N μ := by
  intro m hm
  rw [fockBasis_ofLp]
  have hne : m ≠ n := by
    rintro rfl
    rcases hm with h | h
    · exact h hα
    · exact h hβ
  simp [hne]

lemma slaterDet_mem_spinNumberSector (ηα ηβ : Fin (N + 1)) :
    slaterDet N ηα ηβ ∈ spinNumberSector N (ηα, ηβ) :=
  fockBasis_mem_spinNumberSector _ _ (alphaCount_slaterConfig ηα ηβ) (betaCount_slaterConfig ηα ηβ)

/-- Orthogonal `SymmetryDecomposition` of `FockSpace N` into `(η_α, η_β)` particle-number and
spin-projection sectors (`main.tex:282, 459`). -/
noncomputable def spinNumberDecomp (N : ℕ) :
    SymmetryDecomposition (Fin (N + 1) × Fin (N + 1)) (FockSpace N) where
  sector := spinNumberSector N
  complete _ := inferInstance
  nontrivial μ := by
    refine ⟨⟨⟨slaterDet N μ.1 μ.2, slaterDet_mem_spinNumberSector μ.1 μ.2⟩, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : FockSpace N ↦ v.ofLp (slaterConfig N μ.1 μ.2))
      (congrArg Subtype.val h)
    simp [slaterDet, fockBasis_ofLp] at h0
  pairwise_orthogonal := by
    intro μ ν hμν x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases h1 : alphaCount n = μ.1.1 ∧ betaCount n = μ.2.1
    · have h2 : alphaCount n ≠ ν.1.1 ∨ betaCount n ≠ ν.2.1 := by
        by_contra hc
        push Not at hc
        apply hμν
        exact Prod.ext (Fin.ext (h1.1.symm.trans hc.1)) (Fin.ext (h1.2.symm.trans hc.2))
      simp [hy n h2]
    · have h2 : alphaCount n ≠ μ.1.1 ∨ betaCount n ≠ μ.2.1 := by
        by_contra hc; push Not at hc; exact h1 hc
      simp [hx n h2]
  iSup_eq_top := by
    rw [eq_top_iff]
    intro x _
    rw [fockSpace_eq_sum_fockBasis x]
    refine Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ ?_
    let μ : Fin (N + 1) × Fin (N + 1) :=
      (⟨alphaCount n, Nat.lt_succ_of_le (alphaCount_le n)⟩,
        ⟨betaCount n, Nat.lt_succ_of_le (betaCount_le n)⟩)
    exact Submodule.mem_iSup_of_mem μ (fockBasis_mem_spinNumberSector n μ rfl rfl)

lemma mem_spinNumberSector_iff {μ : Fin (N + 1) × Fin (N + 1)} {x : FockSpace N} :
    x ∈ spinNumberSector N μ ↔
      ∀ n : FockConfig N, (alphaCount n ≠ μ.1.1 ∨ betaCount n ≠ μ.2.1) → x.ofLp n = 0 := by rfl

lemma spinNumberDecomp_sector (N : ℕ) (μ : Fin (N + 1) × Fin (N + 1)) :
    (spinNumberDecomp N).sector μ = spinNumberSector N μ := by rfl

/-- Any bounded operator commuting with `N̂_α` and `N̂_β` is block-diagonal with respect to
`spinNumberDecomp N`. -/
theorem isBlockDiagonal_of_commute_alphaBeta {A : FockSpace N →L[ℂ] FockSpace N}
    (hα : Commute A (alphaNumOp N)) (hβ : Commute A (betaNumOp N)) :
    (spinNumberDecomp N).IsBlockDiagonal A := by
  rw [SymmetryDecomposition.isBlockDiagonal_iff]
  intro μ x hx n hn
  have hxα : alphaNumOp N x = (μ.1.1 : ℂ) • x := by
    ext m
    rw [fockSpace_eq_sum_fockBasis x, map_sum]
    simp only [map_smul, alphaNumOp_fockBasis, smul_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockBasis_ofLp, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hm : alphaCount m = μ.1.1
    · rw [hm, mul_comm]
    · have hx0 : x.ofLp m = 0 := hx m (Or.inl hm)
      simp [hx0]
  have hxβ : betaNumOp N x = (μ.2.1 : ℂ) • x := by
    ext m
    rw [fockSpace_eq_sum_fockBasis x, map_sum]
    simp only [map_smul, betaNumOp_fockBasis, smul_smul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, fockBasis_ofLp, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases hm : betaCount m = μ.2.1
    · rw [hm, mul_comm]
    · have hx0 : x.ofLp m = 0 := hx m (Or.inr hm)
      simp [hx0]
  have hAα : alphaNumOp N (A x) = (μ.1.1 : ℂ) • A x := by
    have hcomm := congrArg (fun T : FockSpace N →L[ℂ] FockSpace N ↦ T x) hα.eq
    change A (alphaNumOp N x) = alphaNumOp N (A x) at hcomm
    rw [← hcomm, hxα, map_smul]
  have hAβ : betaNumOp N (A x) = (μ.2.1 : ℂ) • A x := by
    have hcomm := congrArg (fun T : FockSpace N →L[ℂ] FockSpace N ↦ T x) hβ.eq
    change A (betaNumOp N x) = betaNumOp N (A x) at hcomm
    rw [← hcomm, hxβ, map_smul]
  have hcoord : ∀ y : FockSpace N,
      (alphaNumOp N y).ofLp n = (alphaCount n : ℂ) * y.ofLp n ∧
      (betaNumOp N y).ofLp n = (betaCount n : ℂ) * y.ofLp n := by
    intro y
    constructor
    · conv_lhs => rw [fockSpace_eq_sum_fockBasis y]
      rw [map_sum]
      simp [map_smul, alphaNumOp_fockBasis, smul_smul, fockBasis_ofLp, mul_comm]
    · conv_lhs => rw [fockSpace_eq_sum_fockBasis y]
      rw [map_sum]
      simp [map_smul, betaNumOp_fockBasis, smul_smul, fockBasis_ofLp, mul_comm]
  rcases hn with hne | hne
  · have h1 := congrArg (fun y : FockSpace N ↦ y.ofLp n) hAα
    rw [(hcoord (A x)).1] at h1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hdiff : ((alphaCount n : ℂ) - (μ.1.1 : ℂ)) * (A x).ofLp n = 0 := by linear_combination h1
    have hnz : (alphaCount n : ℂ) - (μ.1.1 : ℂ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hnz
  · have h1 := congrArg (fun y : FockSpace N ↦ y.ofLp n) hAβ
    rw [(hcoord (A x)).2] at h1
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hdiff : ((betaCount n : ℂ) - (μ.2.1 : ℂ)) * (A x).ofLp n = 0 := by linear_combination h1
    have hnz : (betaCount n : ℂ) - (μ.2.1 : ℂ) ≠ 0 := by
      intro h0
      exact hne (Nat.cast_injective (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hnz

/-- Every spin-free excitation `E_{pq}` preserves `(η_α, η_β)` sectors. -/
theorem isBlockDiagonal_excitation (p q : Fin N) :
    (spinNumberDecomp N).IsBlockDiagonal (excitation p q) :=
  isBlockDiagonal_of_commute_alphaBeta (commute_excitation_alphaNumOp p q)
    (commute_excitation_betaNumOp p q)

end SpinNumberSectors

end Papers.arxiv_2403_04737

end
