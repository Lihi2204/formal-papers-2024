module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.OrderZeta

import Mathlib.RingTheory.Norm.Basic

/-!
# Intermediate Modules, Conductors, and Unit Criteria for Quadratic Orders

This module formalizes the classification of intermediate $\mathcal{O}_n$-modules between
$\mathcal{O}_n$ and $\mathcal{O}_0$, the relative conductor identity
$(\mathcal{O}_{n+m} : \mathcal{O}_n) = p^m \mathcal{O}_n$, and the unit criteria
$\mathcal{O}_n^\times = \mathcal{O}_0^\times \cap \mathcal{O}_n$ and
$a + b p^n \Delta \in \mathcal{O}_n^\times \iff a \in \mathcal{O}_K^\times$ ($n \ge 1$) from
Section 3 of Malors Espinosa, *Zeta Functions of Certain Quadratic Orders* (`arXiv:2402.08007v1`).

## Main declarations

- `Papers.«arxiv-2402.08007».intermediate_submodule_eq_mainOrder`,
  `Papers.«arxiv-2402.08007».intermediate_submodule_mul_mem`: every
  $\mathcal{O}_n$-submodule $M$ with $\mathcal{O}_n \subseteq M \subseteq \mathcal{O}_0$
  equals $\mathcal{O}_i$ for a unique $0 \le i \le n$, hence is closed under multiplication.
- `Papers.«arxiv-2402.08007».conductorSubmodule_mainOrder`,
  `Papers.«arxiv-2402.08007».conductorIdeal_mainOrder`: relative conductor
  $(\mathcal{O}_{n+m} : \mathcal{O}_n) = \mathfrak{m}_K^m \mathcal{O}_n$ and ambient
  conductor $(\mathcal{O}_n : \mathcal{O}_0) = \mathfrak{m}_K^n \mathcal{O}_0$.
- `Papers.«arxiv-2402.08007».isUnit_ambient_iff_fst_isUnit`,
  `Papers.«arxiv-2402.08007».isUnit_mainOrder_iff_isUnit_ambient`,
  `Papers.«arxiv-2402.08007».isUnit_mainOrder_iff_fst_isUnit`: unit characterizations in
  $\mathcal{O}_0$ and
  $\mathcal{O}_n$.

## Source correspondence

- Section 3 (`onmodulesunsplit` and its corollary): `intermediate_submodule_eq_mainOrder`,
  `intermediate_submodule_mul_mem`.
- Section 3 (`conductor`): `conductorSubmodule_mainOrder`, `conductorIdeal_mainOrder`.
- Section 3 (`inverseproduct` and unit criteria): `isUnit_ambient_iff_fst_isUnit`,
  `isUnit_mainOrder_iff_isUnit_ambient`, `isUnit_mainOrder_iff_fst_isUnit`.
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace Papers.arxiv_2402_08007

section ModulesUnits

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {O₀ : Type*} [CommRing O₀] [Algebra 𝒪[K] O₀]

/-! ### Section 3 Prop 3.11 & Cor 3.12: Intermediate `O_n`-submodules of `O₀` -/

/-- Every `mainOrder K O₀ n`-submodule `M` of `O₀` containing `1` equals `mainOrder K O₀ i` for
a unique `i ≤ n`. -/
theorem intermediate_submodule_eq_mainOrder (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (M : Submodule (mainOrder K O₀ n) O₀) (h1 : (1 : O₀) ∈ M) :
    ∃! i : ℕ, i ≤ n ∧ (M : Set O₀) = (mainOrder K O₀ i : Set O₀) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let B : Module.Basis (Fin 2) 𝒪[K] O₀ := pb.basis.reindex (finCongr hdim)
  have hOn_le : ∀ z ∈ mainOrder K O₀ n, z ∈ M := fun z hz ↦ by
    have hsmul := M.smul_mem ⟨z, hz⟩ h1
    have hval : (⟨z, hz⟩ : mainOrder K O₀ n) • (1 : O₀) = z := by
      change z * (1 : O₀) = z
      rw [mul_one]
    rwa [hval] at hsmul
  let J : Ideal 𝒪[K] := (M.restrictScalars 𝒪[K]).map (B.coord 1)
  have hpn_mem : p ^ n ∈ J := by
    refine ⟨algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen, hOn_le _ ?_, ?_⟩
    · rw [mainOrder_eq_adjoin pb hdim hp n]
      exact Algebra.subset_adjoin rfl
    · have h0 : algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen =
          algebraMap 𝒪[K] O₀ 0 + algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen := by simp
      rw [Module.Basis.coord_apply, h0]
      exact (powerBasis_repr_add_mul_gen pb hdim 0 (p ^ n)).2
  have hJ_ne : J ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hpn_mem
    exact pow_ne_zero n hp.ne_zero hpn_mem
  obtain ⟨i, hi_eq⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJ_ne hp
  have hi_le : i ≤ n := by
    rw [hi_eq, Ideal.mem_span_singleton] at hpn_mem
    obtain ⟨c, hc⟩ := hpn_mem
    have hval := congrArg (IsDiscreteValuationRing.addVal 𝒪[K]) hc
    rw [IsDiscreteValuationRing.addVal_mul, hp.addVal_pow, hp.addVal_pow] at hval
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      calc (i : ℕ∞) ≤ (i : ℕ∞) + IsDiscreteValuationRing.addVal 𝒪[K] c := le_self_add
        _ = (n : ℕ∞) := hval.symm
    exact Nat.cast_le.mp hle
  have hset : (M : Set O₀) = (mainOrder K O₀ i : Set O₀) := by
    ext z
    simp only [SetLike.mem_coe]
    obtain ⟨a, b, hz⟩ := powerBasis_exists_decomp pb hdim z
    have hcoord1 : B.coord 1 z = b := by
      rw [Module.Basis.coord_apply, hz]
      exact (powerBasis_repr_add_mul_gen pb hdim a b).2
    constructor
    · intro hzM
      have hbJ : b ∈ J := ⟨z, hzM, hcoord1⟩
      rw [hi_eq, Ideal.mem_span_singleton] at hbJ
      obtain ⟨c, rfl⟩ := hbJ
      have h1' : z = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (c * p ^ i) * pb.gen := by
        rw [hz, mul_comm c (p ^ i)]
      rw [mem_mainOrder_iff_exists_unique pb hdim hp i]
      refine ⟨(a, c), h1', ?_⟩
      rintro ⟨a', c'⟩ h'
      obtain ⟨ha, hc⟩ := mainOrder_coords_eq pb hdim hp i (h'.symm.trans h1')
      exact Prod.ext ha hc
    · intro hzOi
      obtain ⟨⟨a', c'⟩, hz', _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp i z).mp hzOi
      have hpi_mem : p ^ i ∈ J := by
        rw [hi_eq]
        exact Ideal.mem_span_singleton_self (p ^ i)
      obtain ⟨w, hwM, hw1⟩ := hpi_mem
      obtain ⟨u, v, hwu⟩ := powerBasis_exists_decomp pb hdim w
      have hv : v = p ^ i := by
        rw [Module.Basis.coord_apply, hwu, (powerBasis_repr_add_mul_gen pb hdim u v).2] at hw1
        exact hw1
      have hgen_mem : algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen ∈ M := by
        have hsub : w - algebraMap 𝒪[K] O₀ u ∈ M := by
          refine M.sub_mem hwM ?_
          have hsmul := M.smul_mem (algebraMap 𝒪[K] (mainOrder K O₀ n) u) h1
          have hval : (algebraMap 𝒪[K] (mainOrder K O₀ n) u) • (1 : O₀) = algebraMap 𝒪[K] O₀ u :=
  by
            change algebraMap 𝒪[K] O₀ u * (1 : O₀) = algebraMap 𝒪[K] O₀ u
            rw [mul_one]
          rwa [hval] at hsmul
        have heq : w - algebraMap 𝒪[K] O₀ u = algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen := by
          rw [hwu, hv, add_sub_cancel_left]
        rwa [heq] at hsub
      have ha'_mem : algebraMap 𝒪[K] O₀ a' ∈ M := by
        have hsmul := M.smul_mem (algebraMap 𝒪[K] (mainOrder K O₀ n) a') h1
        have hval : (algebraMap 𝒪[K] (mainOrder K O₀ n) a') • (1 : O₀) = algebraMap 𝒪[K] O₀ a' :=
  by
          change algebraMap 𝒪[K] O₀ a' * (1 : O₀) = algebraMap 𝒪[K] O₀ a'
          rw [mul_one]
        rwa [hval] at hsmul
      have hc'_mem : algebraMap 𝒪[K] O₀ (c' * p ^ i) * pb.gen ∈ M := by
        have hsmul := M.smul_mem (algebraMap 𝒪[K] (mainOrder K O₀ n) c') hgen_mem
        have hval : (algebraMap 𝒪[K] (mainOrder K O₀ n) c') •
            (algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen) =
            algebraMap 𝒪[K] O₀ (c' * p ^ i) * pb.gen := by
          change algebraMap 𝒪[K] O₀ c' * (algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen) = _
          rw [map_mul, mul_assoc]
        rwa [hval] at hsmul
      rw [hz']
      exact M.add_mem ha'_mem hc'_mem
  refine ⟨i, ⟨hi_le, hset⟩, ?_⟩
  rintro j ⟨_, hjset⟩
  have heq_set : (mainOrder K O₀ j : Set O₀) = (mainOrder K O₀ i : Set O₀) :=
    hjset.symm.trans hset
  have hpi_in_j : algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen ∈ mainOrder K O₀ j := by
    have : algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen ∈ (mainOrder K O₀ i : Set O₀) := by
      rw [SetLike.mem_coe, mainOrder_eq_adjoin pb hdim hp i]
      exact Algebra.subset_adjoin rfl
    rwa [← heq_set] at this
  have hpj_in_i : algebraMap 𝒪[K] O₀ (p ^ j) * pb.gen ∈ mainOrder K O₀ i := by
    have : algebraMap 𝒪[K] O₀ (p ^ j) * pb.gen ∈ (mainOrder K O₀ j : Set O₀) := by
      rw [SetLike.mem_coe, mainOrder_eq_adjoin pb hdim hp j]
      exact Algebra.subset_adjoin rfl
    rwa [heq_set] at this
  have hle_ji : j ≤ i := by
    obtain ⟨⟨a, b⟩, hab, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp j _).mp hpi_in_j
    have h0 : algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen =
        algebraMap 𝒪[K] O₀ 0 + algebraMap 𝒪[K] O₀ (p ^ i) * pb.gen := by simp
    obtain ⟨_, hpi_eq⟩ := powerBasis_eq_iff pb hdim (h0.symm.trans hab)
    have hval := congrArg (IsDiscreteValuationRing.addVal 𝒪[K]) hpi_eq
    rw [IsDiscreteValuationRing.addVal_mul, hp.addVal_pow, hp.addVal_pow] at hval
    have hle : (j : ℕ∞) ≤ (i : ℕ∞) := by
      calc (j : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] b + (j : ℕ∞) := le_add_self
        _ = (i : ℕ∞) := hval.symm
    exact Nat.cast_le.mp hle
  have hle_ij : i ≤ j := by
    obtain ⟨⟨a, b⟩, hab, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp i _).mp hpj_in_i
    have h0 : algebraMap 𝒪[K] O₀ (p ^ j) * pb.gen =
        algebraMap 𝒪[K] O₀ 0 + algebraMap 𝒪[K] O₀ (p ^ j) * pb.gen := by simp
    obtain ⟨_, hpj_eq⟩ := powerBasis_eq_iff pb hdim (h0.symm.trans hab)
    have hval := congrArg (IsDiscreteValuationRing.addVal 𝒪[K]) hpj_eq
    rw [IsDiscreteValuationRing.addVal_mul, hp.addVal_pow, hp.addVal_pow] at hval
    have hle : (i : ℕ∞) ≤ (j : ℕ∞) := by
      calc (i : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] b + (i : ℕ∞) := le_add_self
        _ = (j : ℕ∞) := hval.symm
    exact Nat.cast_le.mp hle
  exact le_antisymm hle_ji hle_ij

/-- Corollary: any `mainOrder K O₀ n`-submodule `M` of `O₀` containing `1` is closed under
multiplication, hence is a `mainOrder K O₀ n`-subalgebra of `O₀`. -/
theorem intermediate_submodule_mul_mem (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (M : Submodule (mainOrder K O₀ n) O₀) (h1 : (1 : O₀) ∈ M) :
    ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
  obtain ⟨i, ⟨_, hset⟩, _⟩ := intermediate_submodule_eq_mainOrder pb hdim n M h1
  intro x hx y hy
  have hx' : x ∈ mainOrder K O₀ i := by rwa [← SetLike.mem_coe, ← hset]
  have hy' : y ∈ mainOrder K O₀ i := by rwa [← SetLike.mem_coe, ← hset]
  have hxy : x * y ∈ (mainOrder K O₀ i : Set O₀) := (mainOrder K O₀ i).mul_mem hx' hy'
  rwa [← hset] at hxy

/-! ### Section 3 Prop 3.13: Conductor submodules and conductor ideals -/

/-- The relative conductor `(𝒪_{n+m} : 𝒪_n)` equals `𝓂[K]^m • 𝒪_n`. -/
theorem conductorSubmodule_mainOrder (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n m : ℕ) :
    (mainOrder K O₀ (n + m)).conductorSubmodule (mainOrder K O₀ n) =
      𝓂[K] ^ m • (mainOrder K O₀ n).toSubmodule := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  ext z
  rw [Subalgebra.mem_conductorSubmodule_iff]
  constructor
  · intro hz
    have hz_in : z ∈ mainOrder K O₀ (n + m) := by
      simpa only [mul_one] using hz 1 (mainOrder K O₀ n).one_mem
    obtain ⟨⟨a, b⟩, rfl, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp (n + m) z).mp hz_in
    have hgen_n : algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen ∈ mainOrder K O₀ n := by
      rw [mainOrder_eq_adjoin pb hdim hp n]
      exact Algebra.subset_adjoin rfl
    have hprod := hz _ hgen_n
    obtain ⟨⟨c, d⟩, hcd, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp (n + m) _).mp hprod
    have hsq := gen_sq_eq pb hdim
    have hexp :
        (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ (n + m)) * pb.gen) *
          (algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen) =
        algebraMap 𝒪[K] O₀ (-(b * p ^ (n + m) * p ^ n * quadNorm pb hdim)) +
          algebraMap 𝒪[K] O₀ (a * p ^ n + b * p ^ (n + m) * p ^ n * quadTrace pb hdim) *
            pb.gen := by
      simp only [map_neg, map_add, map_mul]
      calc
        (algebraMap 𝒪[K] O₀ a +
            algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (p ^ (n + m)) * pb.gen) *
            (algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen)
            = algebraMap 𝒪[K] O₀ a * algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen +
                algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (p ^ (n + m)) *
                  algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen ^ 2 := by ring
        _ = _ := by rw [hsq]; ring
    obtain ⟨_, hsnd⟩ := powerBasis_eq_iff pb hdim (hexp.symm.trans hcd)
    have ha_eq : a * p ^ n = (d - b * p ^ n * quadTrace pb hdim) * p ^ (n + m) := by
      linear_combination hsnd
    rw [pow_add] at ha_eq
    have ha_div : a = (d - b * p ^ n * quadTrace pb hdim) * p ^ m := by
      apply mul_right_cancel₀ (pow_ne_zero n hp.ne_zero)
      linear_combination ha_eq
    have hpm_mem : p ^ m ∈ 𝓂[K] ^ m := by
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]
      exact Ideal.mem_span_singleton_self (p ^ m)
    have hinner : algebraMap 𝒪[K] O₀ (d - b * p ^ n * quadTrace pb hdim) +
        algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen ∈ (mainOrder K O₀ n).toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, mem_mainOrder_iff_exists_unique pb hdim hp n]
      refine ⟨(d - b * p ^ n * quadTrace pb hdim, b), rfl, ?_⟩
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := mainOrder_coords_eq pb hdim hp n hxy.symm
      exact Prod.ext hx hy
    have hrew : algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ (n + m)) * pb.gen =
        p ^ m • (algebraMap 𝒪[K] O₀ (d - b * p ^ n * quadTrace pb hdim) +
          algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen) := by
      rw [ha_div, pow_add, Algebra.smul_def]
      simp only [map_sub, map_mul]
      ring
    rw [hrew]
    exact Submodule.smul_mem_smul hpm_mem hinner
  · intro hz y hy
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr x hx
      rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      obtain ⟨c, rfl⟩ := hr
      have hxy : x * y ∈ mainOrder K O₀ n := (mainOrder K O₀ n).mul_mem hx hy
      obtain ⟨⟨a, b⟩, hxy_eq, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n _).mp hxy
      rw [smul_mul_assoc, hxy_eq, Algebra.smul_def, mem_mainOrder_iff_exists_unique pb hdim hp _]
      have heq : algebraMap 𝒪[K] O₀ (p ^ m * c) *
            (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen) =
          algebraMap 𝒪[K] O₀ (p ^ m * c * a) +
            algebraMap 𝒪[K] O₀ ((c * b) * p ^ (n + m)) * pb.gen := by
        rw [pow_add]
        simp only [map_mul]
        ring
      refine ⟨(p ^ m * c * a, c * b), heq, ?_⟩
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hv⟩ := mainOrder_coords_eq pb hdim hp (n + m) (huv.symm.trans heq)
      exact Prod.ext hu hv
    · intro x₁ x₂ hx₁ hx₂
      rw [add_mul]
      exact (mainOrder K O₀ (n + m)).add_mem hx₁ hx₂

/-- The ambient conductor ideal of `mainOrder K O₀ n` in `O₀` is `𝓂[K]^n O₀`. -/
theorem conductorIdeal_mainOrder (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (n : ℕ) :
    (mainOrder K O₀ n).conductorIdeal = (𝓂[K] ^ n).map (algebraMap 𝒪[K] O₀) := by
  have h0 := conductorSubmodule_mainOrder pb hdim 0 n
  rw [zero_add, mainOrder_zero,
    Subalgebra.conductorSubmodule_top_eq_restrictScalars_conductorIdeal] at h0
  have htop : (⊤ : Subalgebra 𝒪[K] O₀).toSubmodule = (⊤ : Submodule 𝒪[K] O₀) := by
    ext x; simp
  rw [htop] at h0
  ext z
  have hmem := SetLike.ext_iff.mp h0 z
  simpa only [Submodule.restrictScalars_mem, Ideal.smul_top_eq_map] using hmem

/-! ### Section 3 Prop 3.14, Prop 3.15, Theorem 3.16: Unit criteria -/

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- For a rank-2 power basis `pb` of `O₀`, an element `z : O₀` is a unit iff its norm
`Algebra.norm 𝒪[K] z` is a unit in `𝒪[K]`. -/
private lemma isUnit_iff_norm_isUnit (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2) (z : O₀) :
    IsUnit z ↔ IsUnit (Algebra.norm 𝒪[K] z) := by
  constructor
  · intro hz
    exact hz.map (Algebra.norm 𝒪[K])
  · intro hnorm
    obtain ⟨a, b, rfl⟩ := powerBasis_exists_decomp pb hdim z
    rw [norm_add_mul_gen pb hdim a b] at hnorm
    obtain ⟨u, hu⟩ := hnorm
    let conj : O₀ :=
      algebraMap 𝒪[K] O₀ (a + b * quadTrace pb hdim) - algebraMap 𝒪[K] O₀ b * pb.gen
    have hmul : (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) * conj =
        algebraMap 𝒪[K] O₀ (a ^ 2 + a * b * quadTrace pb hdim + b ^ 2 * quadNorm pb hdim) := by
      have hsq := gen_sq_eq pb hdim
      simp only [conj, map_add, map_mul, map_pow]
      calc
        (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * pb.gen) *
            (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (quadTrace pb hdim)
  -
              algebraMap 𝒪[K] O₀ b * pb.gen)
            = algebraMap 𝒪[K] O₀ a ^ 2 +
                algebraMap 𝒪[K] O₀ a * algebraMap 𝒪[K] O₀ b *
                  algebraMap 𝒪[K] O₀ (quadTrace pb hdim) +
                algebraMap 𝒪[K] O₀ b ^ 2 *
                  (algebraMap 𝒪[K] O₀ (quadTrace pb hdim) * pb.gen - pb.gen ^ 2) := by ring
        _ = _ := by rw [hsq]; ring
    refine IsUnit.of_mul_eq_one (conj * algebraMap 𝒪[K] O₀ (u⁻¹ : 𝒪[K]ˣ)) ?_
    rw [← mul_assoc, hmul, ← hu, ← map_mul, Units.mul_inv, map_one]

/-- For `n ≥ 1`, an element `a + b p^n Δ ∈ O_n` is a unit in `O₀` if and only if `a` is a unit
in `𝒪[K]`. -/
theorem isUnit_ambient_iff_fst_isUnit (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) (a b : 𝒪[K]) :
    IsUnit (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen) ↔ IsUnit a := by
  rw [isUnit_iff_norm_isUnit pb hdim, norm_add_mul_gen pb hdim]
  have hp_mem : p ^ n ∈ 𝓂[K] := by
    rw [hp.maximalIdeal_eq]
    have hpow : p ^ n = p * p ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [hpow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)
  have htail_mem : a * (b * p ^ n) * quadTrace pb hdim + (b * p ^ n) ^ 2 * quadNorm pb hdim ∈
      𝓂[K] := by
    refine 𝓂[K].add_mem ?_ ?_
    · rw [show a * (b * p ^ n) * quadTrace pb hdim =
        (a * b * quadTrace pb hdim) * p ^ n by ring]
      exact Ideal.mul_mem_left _ _ hp_mem
    · rw [show (b * p ^ n) ^ 2 * quadNorm pb hdim =
        (b ^ 2 * p ^ n * quadNorm pb hdim) * p ^ n by ring]
      exact Ideal.mul_mem_left _ _ hp_mem
  have hres : Ideal.Quotient.mk 𝓂[K]
        (a ^ 2 + a * (b * p ^ n) * quadTrace pb hdim + (b * p ^ n) ^ 2 * quadNorm pb hdim) =
      Ideal.Quotient.mk 𝓂[K] (a ^ 2) := by
    rw [add_assoc, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr htail_mem, add_zero]
  have hnotmem_iff : ∀ r : 𝒪[K], IsUnit r ↔ Ideal.Quotient.mk 𝓂[K] r ≠ 0 := fun r ↦ by
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, not_not]
  rw [hnotmem_iff, hres, map_pow, pow_ne_zero_iff (by norm_num : 2 ≠ 0), ← hnotmem_iff]

/-- For every `n : ℕ`, the unit group of `mainOrder K O₀ n` is `O₀ˣ ∩ mainOrder K O₀ n`:
an element of `mainOrder K O₀ n` is a unit in `mainOrder K O₀ n` iff it is a unit in `O₀`. -/
theorem isUnit_mainOrder_iff_isUnit_ambient (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    (n : ℕ) (z : mainOrder K O₀ n) :
    IsUnit z ↔ IsUnit (z : O₀) := by
  constructor
  · intro hz
    exact hz.map (mainOrder K O₀ n).val
  · intro hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨u, hu⟩ := hz
      have hinv_mem : (u⁻¹ : O₀ˣ).1 ∈ mainOrder K O₀ 0 := by
        rw [mainOrder_zero]; exact Algebra.mem_top
      exact IsUnit.of_mul_eq_one ⟨(u⁻¹ : O₀ˣ).1, hinv_mem⟩
        (Subtype.ext (by simp [← hu]))
    · obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
      obtain ⟨⟨a, b⟩, hzab, _⟩ := (mem_mainOrder_iff_exists_unique pb hdim hp n z.1).mp z.2
      have ha_unit : IsUnit a :=
        (isUnit_ambient_iff_fst_isUnit pb hdim hp hn a b).mp (hzab ▸ hz)
      obtain ⟨u, hu⟩ := hz
      obtain ⟨x, y, hxy⟩ := powerBasis_exists_decomp pb hdim (u⁻¹ : O₀ˣ).1
      have hmul1 : (z : O₀) * (u⁻¹ : O₀ˣ).1 = 1 := by rw [← hu, Units.mul_inv]
      have hsq := gen_sq_eq pb hdim
      have hprod : (z : O₀) * (u⁻¹ : O₀ˣ).1 =
          algebraMap 𝒪[K] O₀ (a * x - b * p ^ n * y * quadNorm pb hdim) +
            algebraMap 𝒪[K] O₀ (a * y + b * p ^ n * x + b * p ^ n * y * quadTrace pb hdim) *
              pb.gen := by
        rw [hzab, hxy]
        simp only [map_sub, map_add, map_mul]
        calc
          (algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (p ^ n) * pb.gen) *
              (algebraMap 𝒪[K] O₀ x + algebraMap 𝒪[K] O₀ y * pb.gen)
              = algebraMap 𝒪[K] O₀ a * algebraMap 𝒪[K] O₀ x +
                  (algebraMap 𝒪[K] O₀ a * algebraMap 𝒪[K] O₀ y +
                    algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (p ^ n) * algebraMap 𝒪[K] O₀ x) *
                    pb.gen +
                  algebraMap 𝒪[K] O₀ b * algebraMap 𝒪[K] O₀ (p ^ n) * algebraMap 𝒪[K] O₀ y *
                    pb.gen ^ 2 := by ring
          _ = _ := by rw [hsq]; ring
      have h1_decomp : (1 : O₀) = algebraMap 𝒪[K] O₀ 1 + algebraMap 𝒪[K] O₀ 0 * pb.gen := by simp
      obtain ⟨_, hsnd⟩ := powerBasis_eq_iff pb hdim (hprod.symm.trans (hmul1.trans h1_decomp))
      have hpn_dvd_ay : p ^ n ∣ a * y := by
        refine ⟨-(b * x + b * y * quadTrace pb hdim), ?_⟩
        linear_combination hsnd
      have hpn_dvd_y : p ^ n ∣ y := by
        obtain ⟨ua, hua⟩ := ha_unit
        obtain ⟨k, hk⟩ := hpn_dvd_ay
        refine ⟨(ua⁻¹ : 𝒪[K]ˣ) * k, ?_⟩
        calc
          y = (ua⁻¹ : 𝒪[K]ˣ) * (a * y) := by rw [← hua, ← mul_assoc, Units.inv_mul, one_mul]
          _ = (ua⁻¹ : 𝒪[K]ˣ) * (p ^ n * k) := by rw [hk]
          _ = p ^ n * ((ua⁻¹ : 𝒪[K]ˣ) * k) := by ring
      obtain ⟨y₀, hy₀⟩ := hpn_dvd_y
      have h1' : (u⁻¹ : O₀ˣ).1 =
          algebraMap 𝒪[K] O₀ x + algebraMap 𝒪[K] O₀ (y₀ * p ^ n) * pb.gen := by
        rw [hxy, hy₀, mul_comm y₀ (p ^ n)]
      have hinv_mem : (u⁻¹ : O₀ˣ).1 ∈ mainOrder K O₀ n := by
        rw [mem_mainOrder_iff_exists_unique pb hdim hp n]
        refine ⟨(x, y₀), h1', ?_⟩
        rintro ⟨x', y'⟩ h'
        obtain ⟨hx', hy'⟩ := mainOrder_coords_eq pb hdim hp n (h'.symm.trans h1')
        exact Prod.ext hx' hy'
      exact IsUnit.of_mul_eq_one ⟨(u⁻¹ : O₀ˣ).1, hinv_mem⟩ (Subtype.ext hmul1)

/-- For `n ≥ 1`, an element `a + b p^n Δ` of `mainOrder K O₀ n` is a unit in `mainOrder K O₀ n`
if and only if `a` is a unit in `𝒪[K]`. -/
theorem isUnit_mainOrder_iff_fst_isUnit (pb : PowerBasis 𝒪[K] O₀) (hdim : pb.dim = 2)
    {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) (z : mainOrder K O₀ n) (a b : 𝒪[K])
    (hz : (z : O₀) = algebraMap 𝒪[K] O₀ a + algebraMap 𝒪[K] O₀ (b * p ^ n) * pb.gen) :
    IsUnit z ↔ IsUnit a := by
  rw [isUnit_mainOrder_iff_isUnit_ambient pb hdim n z, hz,
    isUnit_ambient_iff_fst_isUnit pb hdim hp hn a b]


end ModulesUnits

end Papers.arxiv_2402_08007
