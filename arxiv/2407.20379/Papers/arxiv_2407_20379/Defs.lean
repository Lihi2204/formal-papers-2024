module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for the Restricted Discrete Fourier Transform

Foundational definitions and basic algebraic identities for W. Riley Casper and Milen Yakimov,
*The restricted Discrete Fourier Transform* (`arXiv:2407.20379`), formulated on Mathlib's cyclic
group `ZMod N` and discrete Fourier transform `ZMod.dft` (`𝓕`):

1. **Discrete intervals and support subspaces**:
   the symmetric discrete interval `[-a, a] ⊆ ZMod N` (`discreteInterval`), its complement
   `[-a, a]'` (`discreteIntervalCompl`), the support subspaces `L²(X)` (`supportSubspace` and
   `l2SupportSubspace`), orthogonal interval projections `P_a` (`intervalProj`) and `P_a^⊥`
   (`intervalComplProj`), the restricted DFT space `𝒞_a := L²([-a, a]) ∩ F_N⁻¹(L²([-a, a]))`
   (`restrictedDFTSubspace`), and the restricted discrete Fourier transform `F_N|_{𝒞_a}`
   (`restrictedDFT`).
2. **Time-band limited operators**:
   `F_N^a := P_a F_N P_a` (`timeBandLimitedDFT`) and `B_N^a := (F_N^a)* F_N^a`
   (`timeBandLimitingOp`), together with their restrictions to `𝒞_a`.
3. **Commuting periodically tridiagonal operators**:
   the operators `J_0` (`j0Op`), `J_1` (`j1Op`), and `J := J_1 - cos(π(2a+1)/N) J_0` (`jOp`),
   their matrix representations `jMatrix`, and the second-order difference coefficients `A(x)`
   (`jCoeffA`) and `B(x)` (`jCoeffB`).
4. **Fourier uniqueness pairs, extremal support, and the extremal basis functions**:
   `isFourierUniquenessPair`, `hasExtremalSupport`, the primitive `N`-th root of unity
   `xiRoot N = exp(2πi/N)`, the trigonometric extremal generator `ψ_a(x)` (`psiFunc`), and its
   modulated translates `ξ^{-kx} ψ_a(x)` (`extremalBasisVec`).

## Main declarations

* `discreteInterval`, `discreteIntervalCompl`, `ncard_discreteInterval`,
  `ncard_discreteIntervalCompl`: symmetric discrete interval `[-a, a]` and its complement.
* `supportSubspace`, `l2SupportSubspace`, `intervalProj`, `intervalComplProj`,
  `restrictedDFTSubspace`, `restrictedDFT`: support subspaces, projections, and the restricted DFT.
* `timeBandLimitedDFT`, `timeBandLimitingOp`, `timeBandLimitedDFT_eq_dft_of_mem`,
  `timeBandLimitingOp_eq_nsmul_of_mem`: time-band limited operators and their action on `𝒞_a`.
* `j0Op`, `j1Op`, `jOp`, `jMatrix`, `jCoeffA`, `jCoeffB`,
  `jOp_eq_difference`: periodically tridiagonal operators and difference representation.
* `isFourierUniquenessPair`, `hasExtremalSupport`, `xiRoot`, `psiFunc`, `extremalBasisVec`:
  Fourier uniqueness pairs, extremal support, and the extremal basis elements.

## Source correspondence

* `restricted-dft.tex` (`arXiv:2407.20379`):
  - Section 1 (`\label{operator-J}`, `\label{psi-basis}`, `\label{tblimF}`, `\label{tblimF2}`,
    `\label{tbF-F}`): `discreteInterval`, `restrictedDFTSubspace`, `restrictedDFT`, `j0Op`,
    `j1Op`, `jOp`, `psiFunc`, `extremalBasisVec`, `timeBandLimitedDFT`, `timeBandLimitingOp`.
  - Section 2: `jCoeffA`, `jCoeffB`, `jOp_eq_difference`, `intervalProj`, `intervalComplProj`.
  - Section 3 (`\label{def:extremal-support}`): `hasExtremalSupport`.
  - Section 6: `isFourierUniquenessPair`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

/-! ### Discrete Intervals and Support Subspaces -/

section DiscreteInterval

/-- The symmetric discrete interval `[-a, a] = {-a, 1-a, ..., a-1, a}` inside `ZMod N`. -/
def discreteInterval (N a : ℕ) : Set (ZMod N) :=
  {x : ZMod N | ∃ k : ℤ, -(a : ℤ) ≤ k ∧ k ≤ (a : ℤ) ∧ x = Int.cast k}

/-- The complement `[-a, a]' = (ZMod N) \ [-a, a]` of the symmetric discrete interval. -/
def discreteIntervalCompl (N a : ℕ) : Set (ZMod N) :=
  (discreteInterval N a)ᶜ

@[simp, grind =]
theorem mem_discreteInterval_iff {N a : ℕ} {x : ZMod N} :
    x ∈ discreteInterval N a ↔ ∃ k : ℤ, -(a : ℤ) ≤ k ∧ k ≤ (a : ℤ) ∧ x = Int.cast k :=
  Iff.rfl

@[simp, grind =]
theorem mem_discreteIntervalCompl_iff {N a : ℕ} {x : ZMod N} :
    x ∈ discreteIntervalCompl N a ↔ x ∉ discreteInterval N a :=
  Iff.rfl

theorem zero_mem_discreteInterval (N a : ℕ) : (0 : ZMod N) ∈ discreteInterval N a :=
  ⟨0, by omega, by omega, by simp⟩

theorem neg_mem_discreteInterval_iff {N a : ℕ} {x : ZMod N} :
    -x ∈ discreteInterval N a ↔ x ∈ discreteInterval N a := by
  constructor
  · rintro ⟨k, hlo, hhi, hxk⟩
    refine ⟨-k, by omega, by omega, ?_⟩
    rw [Int.cast_neg, ← hxk, neg_neg]
  · rintro ⟨k, hlo, hhi, rfl⟩
    exact ⟨-k, by omega, by omega, by push_cast; rfl⟩

/-- Map `Fin (2 * a + 1)` into `ZMod N` via `i ↦ (i : ℤ) - a`. -/
def intervalEmbed (N a : ℕ) (i : Fin (2 * a + 1)) : ZMod N :=
  Int.cast ((i : ℤ) - (a : ℤ))

theorem intervalEmbed_apply (N a : ℕ) (i : Fin (2 * a + 1)) :
    intervalEmbed N a i = Int.cast ((i : ℤ) - (a : ℤ)) :=
  rfl

theorem intervalEmbed_injective {N a : ℕ} (ha : 2 * a + 1 ≤ N) :
    Function.Injective (intervalEmbed N a) := by
  intro i j hij
  have hcast : (Int.cast ((i : ℤ) - (a : ℤ)) : ZMod N) = Int.cast ((j : ℤ) - (a : ℤ)) := hij
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hdiff : ((N : ℤ)) ∣ ((i : ℤ) - (j : ℤ)) := by
    rw [show (i : ℤ) - (j : ℤ) = -(((j : ℤ) - (a : ℤ)) - ((i : ℤ) - (a : ℤ))) by ring]
    exact dvd_neg.mpr hcast
  have hi : (i : ℤ) < 2 * a + 1 := Nat.cast_lt.mpr i.2
  have hj : (j : ℤ) < 2 * a + 1 := Nat.cast_lt.mpr j.2
  have hN : (2 * a + 1 : ℤ) ≤ N := Nat.cast_le.mpr ha
  have habs : |(i : ℤ) - (j : ℤ)| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have hzero : (i : ℤ) - (j : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdiff habs
  exact Fin.ext (by omega)

theorem range_intervalEmbed (N a : ℕ) :
    Set.range (intervalEmbed N a) = discreteInterval N a := by
  ext x
  simp only [Set.mem_range, intervalEmbed, mem_discreteInterval_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i : ℤ) - (a : ℤ), by omega, by omega, rfl⟩
  · rintro ⟨k, hlo, hhi, rfl⟩
    have hnn : 0 ≤ k + (a : ℤ) := by omega
    have hlt : k + (a : ℤ) < ((2 * a + 1 : ℕ) : ℤ) := by push_cast; omega
    refine ⟨⟨(k + (a : ℤ)).toNat, (Int.toNat_lt hnn).mpr hlt⟩, ?_⟩
    have hcoe : (((k + (a : ℤ)).toNat : ℕ) : ℤ) = k + (a : ℤ) := Int.toNat_of_nonneg hnn
    congr 1
    linarith

/-- When `2 * a + 1 ≤ N`, the discrete interval `[-a, a]` has cardinality `2 * a + 1`. -/
theorem ncard_discreteInterval {N a : ℕ} (ha : 2 * a + 1 ≤ N) :
    (discreteInterval N a).ncard = 2 * a + 1 := by
  rw [← range_intervalEmbed, Set.ncard_range_of_injective (intervalEmbed_injective ha),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `2 * a + 1 ≤ N`, the complement `[-a, a]'` has cardinality `N - (2 * a + 1)`. -/
theorem ncard_discreteIntervalCompl {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) :
    (discreteIntervalCompl N a).ncard = N - (2 * a + 1) := by
  have hdisj : Disjoint (discreteInterval N a) (discreteIntervalCompl N a) :=
    disjoint_compl_right
  have hunion : discreteInterval N a ∪ discreteIntervalCompl N a = Set.univ :=
    Set.union_compl_self _
  have huniv : (Set.univ : Set (ZMod N)).ncard = N := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  have hsum := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  rw [hunion, huniv, ncard_discreteInterval ha] at hsum
  omega

end DiscreteInterval

/-! ### Support Subspaces, Projections, and the Restricted DFT -/

section SubspacesAndProjections

/-- The subspace `L²(X)` of complex-valued functions on `ZMod N` supported inside `X ⊆ ZMod N`. -/
def supportSubspace (N : ℕ) (X : Set (ZMod N)) : Submodule ℂ (ZMod N → ℂ) where
  carrier := {f : ZMod N → ℂ | ∀ x ∉ X, f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' c f hf x hx := by simp [hf x hx]

@[simp, grind =]
theorem mem_supportSubspace_iff {N : ℕ} {X : Set (ZMod N)} {f : ZMod N → ℂ} :
    f ∈ supportSubspace N X ↔ ∀ x ∉ X, f x = 0 :=
  Iff.rfl

theorem support_subset_of_mem_supportSubspace {N : ℕ} {X : Set (ZMod N)} {f : ZMod N → ℂ}
    (hf : f ∈ supportSubspace N X) : Function.support f ⊆ X := by
  intro x hx
  by_contra hnx
  exact hx (hf x hnx)

/-- Hilbert-space version of `L²(X)` inside `EuclideanSpace ℂ (ZMod N)`. -/
def l2SupportSubspace (N : ℕ) (X : Set (ZMod N)) : Submodule ℂ (EuclideanSpace ℂ (ZMod N)) where
  carrier := {f | ∀ x ∉ X, f x = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  smul_mem' c f hf x hx := by simp [hf x hx]

@[simp, grind =]
theorem mem_l2SupportSubspace_iff {N : ℕ} {X : Set (ZMod N)} {f : EuclideanSpace ℂ (ZMod N)} :
    f ∈ l2SupportSubspace N X ↔ ∀ x ∉ X, f x = 0 :=
  Iff.rfl

/-- `L²([-a, a])` and `L²([-a, a]')` are orthogonal in `EuclideanSpace ℂ (ZMod N)`. -/
theorem l2SupportSubspace_orthogonal (N a : ℕ) [NeZero N] :
    l2SupportSubspace N (discreteIntervalCompl N a) =
      (l2SupportSubspace N (discreteInterval N a))ᗮ := by
  classical
  ext f
  rw [Submodule.mem_orthogonal (E := EuclideanSpace ℂ (ZMod N)), mem_l2SupportSubspace_iff]
  constructor
  · intro hf u hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x ∈ discreteInterval N a
    · simp [hf x (not_not.mpr hx)]
    · simp [hu x hx]
  · intro horth x hx
    rw [mem_discreteIntervalCompl_iff, not_not] at hx
    let e : EuclideanSpace ℂ (ZMod N) := WithLp.toLp 2 (Pi.single x (1 : ℂ))
    have hmem : e ∈ l2SupportSubspace N (discreteInterval N a) := by
      intro y hy
      simp only [e, Pi.single_apply]
      split_ifs with hyx
      · subst hyx; exact absurd hx hy
      · rfl
    have h0 := horth e hmem
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0
    have hsum : ∑ i : ZMod N, f i * star (e i) = f x := by
      rw [Finset.sum_eq_single x]
      · simp [e]
      · intro i _ hix
        simp [e, Pi.single_eq_of_ne hix]
      · intro h
        exact absurd (Finset.mem_univ x) h
    exact hsum.symm.trans h0

/-- The coordinate projection `P_a : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ)` onto `[-a, a]`. -/
noncomputable def intervalProj (N a : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := by classical exact if x ∈ discreteInterval N a then f x else 0
  map_add' f g := by
    classical
    ext x
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    classical
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The complementary projection `P_a^⊥ = id - P_a` onto `[-a, a]'`. -/
noncomputable def intervalComplProj (N a : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) :=
  LinearMap.id - intervalProj N a

theorem intervalComplProj_apply (N a : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :
    intervalComplProj N a f x = f x - intervalProj N a f x :=
  rfl

theorem intervalProj_apply_of_mem {N a : ℕ} (f : ZMod N → ℂ) {x : ZMod N}
    (hx : x ∈ discreteInterval N a) : intervalProj N a f x = f x := by
  classical
  simp only [intervalProj, LinearMap.coe_mk, AddHom.coe_mk, hx, reduceIte]

theorem intervalProj_apply_of_notMem {N a : ℕ} (f : ZMod N → ℂ) {x : ZMod N}
    (hx : x ∉ discreteInterval N a) : intervalProj N a f x = 0 := by
  classical
  simp only [intervalProj, LinearMap.coe_mk, AddHom.coe_mk, hx, reduceIte]

theorem intervalProj_mem_supportSubspace (N a : ℕ) (f : ZMod N → ℂ) :
    intervalProj N a f ∈ supportSubspace N (discreteInterval N a) :=
  fun _ hx ↦ intervalProj_apply_of_notMem f hx

theorem intervalProj_eq_self_iff {N a : ℕ} {f : ZMod N → ℂ} :
    intervalProj N a f = f ↔ f ∈ supportSubspace N (discreteInterval N a) := by
  constructor
  · intro h x hx
    rw [← h]
    exact intervalProj_apply_of_notMem f hx
  · intro hf
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · exact intervalProj_apply_of_mem f hx
    · rw [intervalProj_apply_of_notMem f hx, hf x hx]

theorem intervalComplProj_mem_supportSubspace (N a : ℕ) (f : ZMod N → ℂ) :
    intervalComplProj N a f ∈ supportSubspace N (discreteIntervalCompl N a) := by
  intro x hx
  rw [mem_discreteIntervalCompl_iff, not_not] at hx
  simp [intervalComplProj, intervalProj_apply_of_mem f hx]

theorem intervalComplProj_eq_self_iff {N a : ℕ} {f : ZMod N → ℂ} :
    intervalComplProj N a f = f ↔ f ∈ supportSubspace N (discreteIntervalCompl N a) := by
  constructor
  · intro h x hx
    rw [← h]
    exact intervalComplProj_mem_supportSubspace N a f x hx
  · intro hf
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · have hfx : f x = 0 := hf x (by simp [hx])
      simp [intervalComplProj, intervalProj_apply_of_mem f hx, hfx]
    · simp [intervalComplProj, intervalProj_apply_of_notMem f hx]

theorem intervalProj_add_intervalComplProj (N a : ℕ) (f : ZMod N → ℂ) :
    intervalProj N a f + intervalComplProj N a f = f := by
  simp [intervalComplProj]

/-- The space `𝒞_a := L²([-a, a]) ∩ F_N⁻¹(L²([-a, a]))` of functions supported on `[-a, a]`
whose discrete Fourier transforms are also supported on `[-a, a]`. -/
noncomputable def restrictedDFTSubspace (N a : ℕ) [NeZero N] : Submodule ℂ (ZMod N → ℂ) :=
  supportSubspace N (discreteInterval N a) ⊓
    (supportSubspace N (discreteInterval N a)).comap (ZMod.dft (N := N) (E := ℂ)).toLinearMap

theorem mem_restrictedDFTSubspace_iff {N a : ℕ} [NeZero N] {f : ZMod N → ℂ} :
    f ∈ restrictedDFTSubspace N a ↔
      f ∈ supportSubspace N (discreteInterval N a) ∧
        𝓕 f ∈ supportSubspace N (discreteInterval N a) :=
  Iff.rfl

theorem dft_mem_restrictedDFTSubspace {N a : ℕ} [NeZero N] {f : ZMod N → ℂ}
    (hf : f ∈ restrictedDFTSubspace N a) :
    𝓕 f ∈ restrictedDFTSubspace N a := by
  refine ⟨hf.2, ?_⟩
  intro x hx
  change 𝓕 (𝓕 f) x = 0
  rw [ZMod.dft_dft]
  dsimp only
  rw [smul_eq_mul]
  have hneg : -x ∉ discreteInterval N a := mt neg_mem_discreteInterval_iff.mp hx
  rw [hf.1 (-x) hneg, mul_zero]

/-- The restricted discrete Fourier transform `F_N|_{𝒞_a} : 𝒞_a →ₗ[ℂ] 𝒞_a`. -/
noncomputable def restrictedDFT (N a : ℕ) [NeZero N] :
    restrictedDFTSubspace N a →ₗ[ℂ] restrictedDFTSubspace N a where
  toFun f := ⟨𝓕 f.1, dft_mem_restrictedDFTSubspace f.2⟩
  map_add' f g := Subtype.ext (ZMod.dft.map_add f.1 g.1)
  map_smul' c f := Subtype.ext (ZMod.dft.map_smul c f.1)

@[simp, grind =]
theorem restrictedDFT_apply_coe {N a : ℕ} [NeZero N] (f : restrictedDFTSubspace N a) :
    (restrictedDFT N a f : ZMod N → ℂ) = 𝓕 f.1 :=
  rfl

/-- The time-band limited discrete Fourier transform `F_N^a := P_a F_N P_a`. -/
noncomputable def timeBandLimitedDFT (N a : ℕ) [NeZero N] :
    (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) :=
  intervalProj N a ∘ₗ (ZMod.dft (N := N) (E := ℂ)).toLinearMap ∘ₗ intervalProj N a

/-- The unnormalized inverse DFT `F_N^*` defined by `(F_N^* f)(x) = ∑_k e^{2π i x k / N} f(k) =
N · (𝓕⁻ f)(x)`. -/
noncomputable def dftAdjoint (N : ℕ) [NeZero N] : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := ∑ k : ZMod N, ZMod.stdAddChar (x * k) * f k
  map_add' f g := by ext x; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

theorem dftAdjoint_eq_nsmul_invDFT {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    dftAdjoint N f = (N : ℂ) • 𝓕⁻ f := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext x
  simp only [dftAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, ZMod.invDFT_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm x k]

theorem dftAdjoint_dft {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    dftAdjoint N (𝓕 f) = (N : ℂ) • f := by
  rw [dftAdjoint_eq_nsmul_invDFT, ZMod.dft.symm_apply_apply]

/-- The time-band limiting operator `B_N^a := (F_N^a)^* F_N^a = P_a F_N^* P_a F_N P_a`. -/
noncomputable def timeBandLimitingOp (N a : ℕ) [NeZero N] :
    (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) :=
  intervalProj N a ∘ₗ dftAdjoint N ∘ₗ timeBandLimitedDFT N a

/-- On `𝒞_a`, `F_N^a` agrees with `F_N` (equation (1.6)). -/
theorem timeBandLimitedDFT_eq_dft_of_mem {N a : ℕ} [NeZero N] {f : ZMod N → ℂ}
    (hf : f ∈ restrictedDFTSubspace N a) :
    timeBandLimitedDFT N a f = 𝓕 f := by
  have h1 : intervalProj N a f = f := intervalProj_eq_self_iff.mpr hf.1
  have h2 : intervalProj N a (𝓕 f) = 𝓕 f := intervalProj_eq_self_iff.mpr hf.2
  simp only [timeBandLimitedDFT, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [h1, h2]

/-- On `𝒞_a`, `B_N^a` acts as multiplication by `N` (equation (1.6)). -/
theorem timeBandLimitingOp_eq_nsmul_of_mem {N a : ℕ} [NeZero N] {f : ZMod N → ℂ}
    (hf : f ∈ restrictedDFTSubspace N a) :
    timeBandLimitingOp N a f = (N : ℂ) • f := by
  have h1 : intervalProj N a ((N : ℂ) • f) = (N : ℂ) • f :=
    intervalProj_eq_self_iff.mpr (Submodule.smul_mem _ _ hf.1)
  simp only [timeBandLimitingOp, LinearMap.coe_comp, Function.comp_apply]
  rw [timeBandLimitedDFT_eq_dft_of_mem hf, dftAdjoint_dft, h1]

end SubspacesAndProjections

/-! ### Commuting Periodically Tridiagonal Operators `J_0`, `J_1`, and `J` -/

section TridiagonalOperators

/-- Diagonal coefficients `b_k = 2 cos(2π k / N)` of `J_0`. -/
noncomputable def j0DiagCoeff (N : ℕ) (k : ZMod N) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ))

theorem j0DiagCoeff_apply (N : ℕ) (k : ZMod N) :
    j0DiagCoeff N k = 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ)) :=
  rfl

/-- Off-diagonal coefficients `a_k = cos(π(2k - 1) / N)` of `J_1`. -/
noncomputable def j1OffDiagCoeff (N : ℕ) (k : ZMod N) : ℝ :=
  Real.cos (Real.pi * (2 * (k.val : ℝ) - 1) / (N : ℝ))

theorem j1OffDiagCoeff_apply (N : ℕ) (k : ZMod N) :
    j1OffDiagCoeff N k = Real.cos (Real.pi * (2 * (k.val : ℝ) - 1) / (N : ℝ)) :=
  rfl

/-- Difference-operator off-diagonal coefficient `A(x) = cos(π(2x+1)/N) - cos(π(2a+1)/N)`. -/
noncomputable def jCoeffA (N a : ℕ) (x : ZMod N) : ℝ :=
  Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) / (N : ℝ)) -
    Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ))

theorem jCoeffA_apply (N a : ℕ) (x : ZMod N) :
    jCoeffA N a x = Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) / (N : ℝ)) -
      Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) :=
  rfl

/-- Difference-operator diagonal coefficient `B(x) = -2 cos(π(2a+1)/N) cos(2π x / N)`. -/
noncomputable def jCoeffB (N a : ℕ) (x : ZMod N) : ℝ :=
  -2 * Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) *
    Real.cos (2 * Real.pi * (x.val : ℝ) / (N : ℝ))

/-- The first commuting periodically tridiagonal operator `J_0` on `ZMod N → ℂ`:
`(J_0 f)(x) = f(x + 1) + b_x f(x) + f(x - 1)`. -/
noncomputable def j0Op (N : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := f (x + 1) + (j0DiagCoeff N x : ℂ) * f x + f (x - 1)
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem j0Op_apply (N : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :
    j0Op N f x = f (x + 1) + (j0DiagCoeff N x : ℂ) * f x + f (x - 1) :=
  rfl

/-- The second commuting periodically tridiagonal operator `J_1` on `ZMod N → ℂ`:
`(J_1 f)(x) = a_{x+1} f(x + 1) + a_x f(x - 1)`. -/
noncomputable def j1Op (N : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) where
  toFun f x := (j1OffDiagCoeff N (x + 1) : ℂ) * f (x + 1) + (j1OffDiagCoeff N x : ℂ) * f (x - 1)
  map_add' f g := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem j1Op_apply (N : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :
    j1Op N f x =
      (j1OffDiagCoeff N (x + 1) : ℂ) * f (x + 1) + (j1OffDiagCoeff N x : ℂ) * f (x - 1) :=
  rfl

/-- The operator `J := J_1 - cos(π(2a+1)/N) J_0` (equation (1.1)). -/
noncomputable def jOp (N a : ℕ) : (ZMod N → ℂ) →ₗ[ℂ] (ZMod N → ℂ) :=
  j1Op N - (Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) : ℂ) • j0Op N

theorem j1OffDiagCoeff_add_one {N : ℕ} [NeZero N] (x : ZMod N) :
    j1OffDiagCoeff N (x + 1) = Real.cos (Real.pi * (2 * (x.val : ℝ) + 1) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hxlt : x.val < N := ZMod.val_lt x
  simp only [j1OffDiagCoeff]
  rcases Nat.lt_or_ge (x.val + 1) N with hlt | hge
  · have h1 : (1 : ZMod N).val = 1 := by
      simpa [Nat.mod_eq_of_lt (by omega : 1 < N)] using (ZMod.val_natCast (n := N) 1)
    have hval : (x + 1).val = x.val + 1 := by
      rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hlt]
    rw [hval]
    push_cast
    ring_nf
  · have hx1 : x.val + 1 = N := by omega
    have h1 : (1 : ZMod N).val = 1 % N := by simpa using ZMod.val_natCast N 1
    have hx0 : x + 1 = 0 := by
      apply ZMod.val_injective N
      rw [ZMod.val_zero, ZMod.val_add, h1, Nat.add_mod_mod, hx1, Nat.mod_self]
    rw [hx0, ZMod.val_zero]
    have hxval : (x.val : ℝ) = (N : ℝ) - 1 := by
      have : (x.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hx1
      linarith
    rw [hxval]
    have harg : Real.pi * (2 * ((N : ℝ) - 1) + 1) / (N : ℝ) =
        Real.pi * (2 * ((0 : ℕ) : ℝ) - 1) / (N : ℝ) + 2 * Real.pi := by
      simp only [Nat.cast_zero]
      field_simp
      ring
    rw [harg, Real.cos_add_two_pi]

/-- Second-order difference operator identity `J f(x) = A(x) f(x+1) + B(x) f(x) + A(x-1) f(x-1)`. -/
theorem jOp_eq_difference {N a : ℕ} [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) :
    jOp N a f x =
      (jCoeffA N a x : ℂ) * f (x + 1) +
        (jCoeffB N a x : ℂ) * f x +
        (jCoeffA N a (x - 1) : ℂ) * f (x - 1) := by
  have hx1 : x - 1 + 1 = x := sub_add_cancel x 1
  change ((j1OffDiagCoeff N (x + 1) : ℂ) * f (x + 1) + (j1OffDiagCoeff N x : ℂ) * f (x - 1)) -
      (Real.cos (Real.pi * (2 * (a : ℝ) + 1) / (N : ℝ)) : ℂ) *
        (f (x + 1) + (j0DiagCoeff N x : ℂ) * f x + f (x - 1)) = _
  rw [j1OffDiagCoeff_add_one x, ← hx1, j1OffDiagCoeff_add_one (x - 1)]
  simp only [jCoeffA, jCoeffB, j0DiagCoeff]
  push_cast
  ring_nf

/-- Real matrix representation of `J` in the standard basis of `ZMod N`. -/
noncomputable def jMatrix (N a : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun x y ↦
    (if y = x + 1 then jCoeffA N a x else 0) +
      (if y = x then jCoeffB N a x else 0) +
      (if y = x - 1 then jCoeffA N a (x - 1) else 0)

theorem jMatrix_apply (N a : ℕ) (x y : ZMod N) :
    jMatrix N a x y =
      (if y = x + 1 then jCoeffA N a x else 0) +
        (if y = x then jCoeffB N a x else 0) +
        (if y = x - 1 then jCoeffA N a (x - 1) else 0) :=
  rfl

theorem jMatrix_mulVec_eq_jOp {N a : ℕ} [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) :
    ((jMatrix N a).map Complex.ofReal).mulVec f x = jOp N a f x := by
  rw [jOp_eq_difference]
  simp only [Matrix.mulVec, dotProduct, jMatrix, Matrix.map_apply, Matrix.of_apply,
    Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_zero]
  simp_rw [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, reduceIte]

end TridiagonalOperators

/-! ### Fourier Uniqueness Pairs, Extremal Support, and the Generator `ψ_a` -/

section ExtremalGenerator

/-- A pair `(A, B)` of subsets of `ZMod N` is a *Fourier uniqueness pair* if any function
`f : ZMod N → ℂ` vanishing on `A` whose discrete Fourier transform vanishes on `B` is identically
zero. -/
def isFourierUniquenessPair (N : ℕ) [NeZero N] (A B : Set (ZMod N)) : Prop :=
  ∀ f : ZMod N → ℂ, (∀ x ∈ A, f x = 0) → (∀ k ∈ B, 𝓕 f k = 0) → f = 0

/-- Definition 3.2: `f : ZMod N → ℂ` is a *function of extremal support* if every `g : ZMod N → ℂ`
with `supp(g) ⊆ supp(f)` and `supp(𝓕 g) ⊆ supp(𝓕 f)` is a scalar multiple of `f`. -/
def hasExtremalSupport (N : ℕ) [NeZero N] (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ,
    Function.support g ⊆ Function.support f →
    Function.support (𝓕 g) ⊆ Function.support (𝓕 f) →
    ∃ μ : ℂ, g = μ • f

/-- The primitive `N`-th root of unity `ξ := exp(2π i / N)`. -/
noncomputable def xiRoot (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

theorem xiRoot_eq_stdAddChar_one (N : ℕ) [NeZero N] :
    xiRoot N = ZMod.stdAddChar (1 : ZMod N) := by
  simpa [xiRoot] using (ZMod.stdAddChar_coe (N := N) 1).symm

/-- The extremal support generator `ψ_a : ZMod N → ℂ` supported on `[-a, a]` (Spectral Theorem (a)):
for `x ∈ {-a, ..., a}` (when `2 * a + 1 ≤ N`),
`ψ_a(x) = exp(i π (r - 1) x / N) ∏_{k=1}^{N - 2a - 1} sin(π(a + k - x) / N)`,
where `r = 4a + 2 - N`. -/
noncomputable def psiFunc (N a : ℕ) (x : ZMod N) : ℂ := by
  classical
  exact if hx : x ∈ discreteInterval N a then
    let idx : ℤ := (Classical.choose hx)
    let r : ℤ := 4 * (a : ℤ) + 2 - (N : ℤ)
    Complex.exp (Real.pi * Complex.I * (r - 1) * (idx : ℂ) / (N : ℂ)) *
      ∏ k ∈ Finset.Icc 1 (N - 2 * a - 1),
        (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (idx : ℝ)) / (N : ℝ)) : ℂ)
  else
    0

theorem psiFunc_apply_of_notMem {N a : ℕ} {x : ZMod N} (hx : x ∉ discreteInterval N a) :
    psiFunc N a x = 0 := by
  classical
  simp [psiFunc, hx]

/-- Explicit evaluation of `psiFunc N a` at `(j : ZMod N)` for an integer `-a ≤ j ≤ a` when
`2 * a + 1 ≤ N`. -/
theorem psiFunc_intCast {N a : ℕ} (ha : 2 * a + 1 ≤ N) {j : ℤ}
    (hj_lo : -(a : ℤ) ≤ j) (hj_hi : j ≤ (a : ℤ)) :
    psiFunc N a (Int.cast j) =
      Complex.exp (Real.pi * Complex.I * ((4 * (a : ℤ) + 2 - (N : ℤ) - 1 : ℤ) : ℂ) *
        (j : ℂ) / (N : ℂ)) *
      ∏ k ∈ Finset.Icc 1 (N - 2 * a - 1),
        (Real.sin (Real.pi * ((a : ℝ) + (k : ℝ) - (j : ℝ)) / (N : ℝ)) : ℂ) := by
  classical
  have hx : (Int.cast j : ZMod N) ∈ discreteInterval N a := ⟨j, hj_lo, hj_hi, rfl⟩
  simp only [psiFunc, hx, dite_true]
  have hspec := Classical.choose_spec hx
  have hcast : (Int.cast (Classical.choose hx) : ZMod N) = Int.cast j := hspec.2.2.symm
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hcast
  have hdiff : ((N : ℤ)) ∣ (Classical.choose hx - j) := by
    rw [show Classical.choose hx - j = -(j - Classical.choose hx) by ring]
    exact dvd_neg.mpr hcast
  have hN : (2 * a + 1 : ℤ) ≤ N := Nat.cast_le.mpr ha
  have h1 := hspec.1
  have h2 := hspec.2.1
  have habs : |Classical.choose hx - j| < N := abs_lt.mpr ⟨by omega, by omega⟩
  have heq : Classical.choose hx = j := by
    have hz := Int.eq_zero_of_abs_lt_dvd hdiff habs
    omega
  simp only [heq]
  congr 1
  push_cast
  ring_nf

/-- The `k`-th extremal basis element `x ↦ ξ^{-k x} ψ_a(x)` on `ZMod N`. -/
noncomputable def extremalBasisVec (N a k : ℕ) [NeZero N] (x : ZMod N) : ℂ :=
  ZMod.stdAddChar (-((k : ZMod N) * x)) * psiFunc N a x

end ExtremalGenerator

end Papers.arxiv_2407_20379
