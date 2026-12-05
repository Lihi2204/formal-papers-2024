module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Papers.arxiv_2408_12711.MalcevNeumannAlgebra
public import Papers.arxiv_2408_12711.ValuedDivisionAlgebra

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RingTheory.HahnSeries.EmbDomain
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Center, Henselianity, Degree, Index, and Value-Group Quotient of `IteratedLaurentDivAlg`

This module continues `Papers.arxiv-2408.12711.MalcevNeumannAlgebra` (in Lean with standard
axioms), establishing the structural properties of the iterated twisted Laurent division algebra
`IteratedLaurentDivAlg k n ζ` from lines 196–220 of `arXiv:2408.12711`:

- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.centerValueSubgroup`: the subgroup
  $\Gamma_F = \bigoplus_{i=1}^r (n_i \mathbb{Z} \oplus n_i \mathbb{Z}) \le \Gamma_D$.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.IteratedLaurentCenter`: the central subfield
  $F = k((x_1^{n_1}))((y_1^{n_1}))\cdots((x_r^{n_r}))((y_r^{n_r}))$ of series supported on
  `centerValueSubgroup n`, together with its `Field` structure, `Algebra F D`, `IsScalarTower`,
  and `centerEquivHahnSeries : IteratedLaurentCenter k n ζ hζ ≃+* HahnSeries (RlexIntVec r) k`.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.iteratedLaurentCenter_eq_center` and
  `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.isCentral_of_center`: proof that
  `IteratedLaurentCenter` equals the center of `IteratedLaurentDivAlg k n ζ` when each
  $n_i > 0$ and $\zeta$ is a primitive $\mathrm{lcm}(n_1, \dots, n_r)$-th root of unity.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.isHenselianValuedField_centerValuation` and
  `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.residueFieldCenterEquiv`: Henselianity of the
  restricted valuation on `IteratedLaurentCenter` and isomorphism of its residue field with $k$.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.monomialOneBasis`,
  `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.finrank_iteratedLaurentDivAlg`,
  `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.deg_iteratedLaurentDivAlg`,
  `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.index_iteratedLaurentDivAlg`: explicit
  $F$-basis $\{x_1^{i_1} y_1^{j_1} \cdots x_r^{i_r} y_r^{j_r} : 0 \le i_l, j_l < n_l\}$ of
  cardinality $(\prod_i n_i)^2$, showing $\deg_F(D) = \mathrm{ind}_F(D) = \prod_{i=1}^r n_i$.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg.valueGroupQuotientEquiv`: additive
  isomorphism $\Gamma_D / \Gamma_F \simeq+ \prod_{i=1}^r (\mathbb{Z}/n_i\mathbb{Z} \times
  \mathbb{Z}/n_i\mathbb{Z})$.

## Source correspondence

- `main.tex` lines 196–220: all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12711

universe u

namespace IteratedLaurentDivAlg

section CenterSubgroupAndScale

variable {r : ℕ}

/-- The center value subgroup $\Gamma_F = \bigoplus_{i=1}^r (n_i \mathbb{Z} \oplus n_i \mathbb{Z})$
inside `RlexIntVec r`. -/
def centerValueSubgroup (n : Fin r → ℕ) : AddSubgroup (RlexIntVec r) where
  carrier := {α : RlexIntVec r | ∀ i : Fin r, (n i : ℤ) ∣ xExp α i ∧ (n i : ℤ) ∣ yExp α i}
  zero_mem' _ := ⟨dvd_zero _, dvd_zero _⟩
  add_mem' {_ _} hα hβ i := ⟨dvd_add (hα i).1 (hβ i).1, dvd_add (hα i).2 (hβ i).2⟩
  neg_mem' {_} hα i := ⟨dvd_neg.mpr (hα i).1, dvd_neg.mpr (hα i).2⟩

@[simp, grind =]
theorem mem_centerValueSubgroup_iff (n : Fin r → ℕ) (α : RlexIntVec r) :
    α ∈ centerValueSubgroup n ↔ ∀ i : Fin r, (n i : ℤ) ∣ xExp α i ∧ (n i : ℤ) ∣ yExp α i :=
  Iff.rfl

/-- Rescaling order-preserving homomorphism $\Gamma \hookrightarrow \Gamma$ sending
$(i_l, j_l) \mapsto (n_l i_l, n_l j_l)$, whose image is `centerValueSubgroup n` when
$\forall i, 0 < n_i$. -/
def scaleRlexOrderAddMonoidHom {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) :
    RlexIntVec r →+o RlexIntVec r where
  toFun α := rlexOfPair fun i ↦ ((n i : ℤ) * xExp α i, (n i : ℤ) * yExp α i)
  map_zero' := by ext i <;> simp
  map_add' α β := by ext i <;> simp [mul_add]
  monotone' α β hab := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine le_of_lt ?_
      rw [RlexIntVec.lt_def] at hlt ⊢
      obtain ⟨k, hkeq, hklt⟩ := hlt
      refine ⟨k, fun j hjk ↦ ?_, ?_⟩
      · have hj : α.toColexVal j = β.toColexVal j := hkeq j hjk
        rcases Nat.mod_two_eq_zero_or_one j.1 with h0 | h1
        · have hj' : j = xSlot ⟨j.1 / 2, by omega⟩ := by ext; simp [xSlot_val]; omega
          have hxj : xExp α ⟨j.1 / 2, by omega⟩ = xExp β ⟨j.1 / 2, by omega⟩ := by
            rw [xExp_def, xExp_def, ← hj']; exact hj
          rw [toColexVal_rlexOfPair_apply, toColexVal_rlexOfPair_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
            ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hxj]
        · have hj' : j = ySlot ⟨j.1 / 2, by omega⟩ := by ext; simp [ySlot_val]; omega
          have hyj : yExp α ⟨j.1 / 2, by omega⟩ = yExp β ⟨j.1 / 2, by omega⟩ := by
            rw [yExp_def, yExp_def, ← hj']; exact hj
          rw [toColexVal_rlexOfPair_apply, toColexVal_rlexOfPair_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) (by decide),
            ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) (by decide), hyj]
      · rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
        · have hk' : k = xSlot ⟨k.1 / 2, by omega⟩ := by ext; simp [xSlot_val]; omega
          have hxk : xExp α ⟨k.1 / 2, by omega⟩ < xExp β ⟨k.1 / 2, by omega⟩ := by
            rw [xExp_def, xExp_def, ← hk']; exact hklt
          rw [toColexVal_rlexOfPair_apply, toColexVal_rlexOfPair_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
          exact mul_lt_mul_of_pos_left hxk (Int.natCast_pos.mpr (hn ⟨k.1 / 2, by omega⟩))
        · have hk' : k = ySlot ⟨k.1 / 2, by omega⟩ := by ext; simp [ySlot_val]; omega
          have hyk : yExp α ⟨k.1 / 2, by omega⟩ < yExp β ⟨k.1 / 2, by omega⟩ := by
            rw [yExp_def, yExp_def, ← hk']; exact hklt
          rw [toColexVal_rlexOfPair_apply, toColexVal_rlexOfPair_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) (by decide),
            ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) (by decide)]
          exact mul_lt_mul_of_pos_left hyk (Int.natCast_pos.mpr (hn ⟨k.1 / 2, by omega⟩))

@[simp]
theorem xExp_scaleRlex {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) (α : RlexIntVec r) (i : Fin r) :
    xExp (scaleRlexOrderAddMonoidHom hn α) i = (n i : ℤ) * xExp α i :=
  xExp_rlexOfPair _ i

@[simp]
theorem yExp_scaleRlex {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) (α : RlexIntVec r) (i : Fin r) :
    yExp (scaleRlexOrderAddMonoidHom hn α) i = (n i : ℤ) * yExp α i :=
  yExp_rlexOfPair _ i

theorem scaleRlexOrderAddMonoidHom_strictMono {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) :
    StrictMono (scaleRlexOrderAddMonoidHom hn) := by
  refine (scaleRlexOrderAddMonoidHom hn).monotone'.strictMono_of_injective fun α β h ↦ ?_
  ext i
  · exact Int.eq_of_mul_eq_mul_left (Int.natCast_pos.mpr (hn i)).ne'
      (by simpa using congrArg (fun γ ↦ xExp γ i) h)
  · exact Int.eq_of_mul_eq_mul_left (Int.natCast_pos.mpr (hn i)).ne'
      (by simpa using congrArg (fun γ ↦ yExp γ i) h)

theorem scaleRlex_le_iff {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) (α β : RlexIntVec r) :
    scaleRlexOrderAddMonoidHom hn α ≤ scaleRlexOrderAddMonoidHom hn β ↔ α ≤ β :=
  (scaleRlexOrderAddMonoidHom_strictMono hn).le_iff_le

/-- Order embedding induced by `scaleRlexOrderAddMonoidHom`. -/
def scaleRlexOrderEmbedding {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) :
    RlexIntVec r ↪o RlexIntVec r where
  toFun := scaleRlexOrderAddMonoidHom hn
  inj' := (scaleRlexOrderAddMonoidHom_strictMono hn).injective
  map_rel_iff' := scaleRlex_le_iff hn _ _

theorem mem_range_scaleRlex_iff {n : Fin r → ℕ} (hn : ∀ i, 0 < n i) (α : RlexIntVec r) :
    α ∈ Set.range (scaleRlexOrderAddMonoidHom hn) ↔ α ∈ centerValueSubgroup n := by
  constructor
  · rintro ⟨β, rfl⟩ i
    exact ⟨⟨xExp β i, by simp⟩, ⟨yExp β i, by simp⟩⟩
  · intro hα
    refine ⟨rlexOfPair fun i ↦ ((xExp α i) / (n i : ℤ), (yExp α i) / (n i : ℤ)), ?_⟩
    ext i
    · rw [xExp_scaleRlex, xExp_rlexOfPair]
      exact Int.mul_ediv_cancel' (hα i).1
    · rw [yExp_scaleRlex, yExp_rlexOfPair]
      exact Int.mul_ediv_cancel' (hα i).2

end CenterSubgroupAndScale

section CenterSubalgebra

variable {k : Type u} [Field k] {r : ℕ}

theorem cocycleFactor_eq_one_of_mem_centerValueSubgroup_left
    (n : Fin r → ℕ) (ζ : kˣ) {α β : RlexIntVec r}
    (hα : α ∈ centerValueSubgroup n) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    cocycleFactor n ζ α β = 1 := by
  rw [cocycleFactor_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := (hα i).2
  have hpow_z : zetaFactor n ζ i ^ (n i : ℤ) = 1 := by
    have hpow : zetaFactor n ζ i ^ n i = 1 := by
      rw [zetaFactor_def, ← pow_mul, Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ i)), hζ]
    rw [← zpow_natCast] at hpow
    exact hpow
  rw [hm]
  calc
    zetaFactor n ζ i ^ (-(↑(n i) * m * xExp β i))
      = (zetaFactor n ζ i ^ (n i : ℤ)) ^ (-(m * xExp β i)) := by
          rw [← zpow_mul]; congr 1; ring
    _ = 1 := by rw [hpow_z, one_zpow]

theorem cocycleFactor_eq_one_of_mem_centerValueSubgroup_right
    (n : Fin r → ℕ) (ζ : kˣ) {α β : RlexIntVec r}
    (hβ : β ∈ centerValueSubgroup n) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    cocycleFactor n ζ α β = 1 := by
  rw [cocycleFactor_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := (hβ i).1
  have hpow_z : zetaFactor n ζ i ^ (n i : ℤ) = 1 := by
    have hpow : zetaFactor n ζ i ^ n i = 1 := by
      rw [zetaFactor_def, ← pow_mul, Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ i)), hζ]
    rw [← zpow_natCast] at hpow
    exact hpow
  rw [hm]
  calc
    zetaFactor n ζ i ^ (-(yExp α i * (↑(n i) * m)))
      = (zetaFactor n ζ i ^ (n i : ℤ)) ^ (-(yExp α i * m)) := by
          rw [← zpow_mul]; congr 1; ring
    _ = 1 := by rw [hpow_z, one_zpow]

end CenterSubalgebra

section CenterDef

/-- The central Hahn subfield
$F = k((x_1^{n_1}))((y_1^{n_1}))\cdots((x_r^{n_r}))((y_r^{n_r}))$ inside
`IteratedLaurentDivAlg k n ζ`, consisting of series whose support lies in `centerValueSubgroup n`.
-/
def IteratedLaurentCenter (k : Type u) [Field k] {r : ℕ} (n : Fin r → ℕ) (ζ : kˣ)
    (_hζ : ζ ^ Finset.univ.lcm n = 1) : Subalgebra k (IteratedLaurentDivAlg k n ζ) where
  carrier := {f : IteratedLaurentDivAlg k n ζ | f.support ⊆ centerValueSubgroup n}
  mul_mem' {f g} hf hg := (support_mul_subset f g).trans fun γ hγ ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := hγ
    exact AddSubgroup.add_mem _ (hf hu) (hg hv)
  one_mem' := by
    intro α hα
    rw [support_one, Set.mem_singleton_iff] at hα
    subst hα
    exact AddSubgroup.zero_mem _
  add_mem' {f g} hf hg := (support_add_subset f g).trans (Set.union_subset hf hg)
  zero_mem' := by simp
  algebraMap_mem' a := fun α hα ↦ by
    rw [algebraMap_apply] at hα
    have hsub := support_monomial_subset (0 : RlexIntVec r) a hα
    rw [Set.mem_singleton_iff] at hsub
    subst hsub
    exact AddSubgroup.zero_mem _

end CenterDef

section CenterSubalgebra

variable {k : Type u} [Field k] {r : ℕ}

@[simp, grind =]
theorem mem_iteratedLaurentCenter_iff {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) (f : IteratedLaurentDivAlg k n ζ) :
    f ∈ IteratedLaurentCenter k n ζ hζ ↔ f.support ⊆ centerValueSubgroup n :=
  Iff.rfl

theorem iteratedLaurentCenter_le_center {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    IteratedLaurentCenter k n ζ hζ ≤ Subalgebra.center k (IteratedLaurentDivAlg k n ζ) := by
  intro f hf
  rw [Subalgebra.mem_center_iff]
  intro g
  ext γ
  rw [mul_coeff, mul_coeff]
  have h1 :
      Finset.antidiagonal g.isPWO_support f.isPWO_support γ =
        (Finset.antidiagonal f.isPWO_support g.isPWO_support γ).map
          (Equiv.prodComm (RlexIntVec r) (RlexIntVec r)).toEmbedding := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_map, Equiv.toEmbedding_apply,
      Equiv.prodComm_apply, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv⟩
      exact ⟨v, u, ⟨hv, hu, by rw [add_comm, huv]⟩, rfl, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl, rfl⟩
      exact ⟨hb, ha, by rw [add_comm, hab]⟩
  rw [h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hu : u ∈ centerValueSubgroup n := hf huv.1
  simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [cocycleFactor_eq_one_of_mem_centerValueSubgroup_left n ζ hu hζ,
    cocycleFactor_eq_one_of_mem_centerValueSubgroup_right n ζ hu hζ]
  ring

theorem mem_center_support_subset {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n))
    {f : IteratedLaurentDivAlg k n ζ}
    (hf : f ∈ Subalgebra.center k (IteratedLaurentDivAlg k n ζ)) :
    f.support ⊆ centerValueSubgroup n := by
  rw [Subalgebra.mem_center_iff] at hf
  intro α hα i
  have hx := congrArg (fun z : IteratedLaurentDivAlg k n ζ ↦ z.coeff (α + xBasis i)) (hf (xGen i))
  have hy := congrArg (fun z : IteratedLaurentDivAlg k n ζ ↦ z.coeff (yBasis i + α)) (hf (yGen i))
  have hx_eq :
      (xGen i * f).coeff (α + xBasis i) = f.coeff α ∧
        (f * xGen i).coeff (α + xBasis i) =
          f.coeff α * (cocycleFactor n ζ α (xBasis i) : k) := by
    have hL : xGen i * f =
        ⟨fun γ ↦ f.coeff (γ - xBasis i), by
          refine (f.isPWO_support.image_of_monotone (f := fun a ↦ a + xBasis i)
            (fun a b hab ↦ add_le_add hab le_rfl)).mono ?_
          intro γ hγ
          rw [Function.mem_support] at hγ
          exact ⟨γ - xBasis i, hγ, sub_add_cancel _ _⟩⟩ := by
      ext γ
      rw [xGen_def, monomialOne_def, mul_coeff_of_subset (Set.isPWO_singleton (xBasis i))
        f.isPWO_support (support_monomial_subset _ _) Set.Subset.rfl γ]
      by_cases hγ : f.coeff (γ - xBasis i) = 0
      · rw [hγ]
        refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
        rw [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support] at huv
        rcases huv with ⟨rfl, hv, hsum⟩
        have hv_eq : v = γ - xBasis i := eq_sub_of_add_eq' hsum
        exact absurd (hv_eq ▸ hγ) hv
      · have hset :
            Finset.antidiagonal (Set.isPWO_singleton (xBasis i)) f.isPWO_support γ =
              {(xBasis i, γ - xBasis i)} := by
          ext ⟨u, v⟩
          simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
            Finset.mem_singleton, Prod.ext_iff]
          exact ⟨fun ⟨hu, _, hsum⟩ ↦ ⟨hu, eq_sub_of_add_eq' (hu ▸ hsum)⟩,
            by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hγ, add_sub_cancel _ _⟩⟩
        rw [hset, Finset.sum_singleton, monomial_coeff_same, cocycleFactor_xBasis_left,
          Units.val_one, one_mul, mul_one]
    have hR : (f * xGen i).coeff (α + xBasis i) =
        f.coeff α * (cocycleFactor n ζ α (xBasis i) : k) := by
      rw [xGen_def, monomialOne_def, mul_coeff_of_subset f.isPWO_support
        (Set.isPWO_singleton (xBasis i)) Set.Subset.rfl (support_monomial_subset _ _)
        (α + xBasis i)]
      have hset :
          Finset.antidiagonal f.isPWO_support (Set.isPWO_singleton (xBasis i)) (α + xBasis i) =
            {(α, xBasis i)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
          Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨_, hv, hsum⟩ ↦ ⟨add_right_cancel (hv ▸ hsum), hv⟩,
          by rintro ⟨rfl, rfl⟩; exact ⟨hα, rfl, rfl⟩⟩
      rw [hset, Finset.sum_singleton, monomial_coeff_same, mul_one]
    exact ⟨by rw [hL]; simp, hR⟩
  have hy_eq :
      (yGen i * f).coeff (yBasis i + α) =
          f.coeff α * (cocycleFactor n ζ (yBasis i) α : k) ∧
        (f * yGen i).coeff (yBasis i + α) = f.coeff α := by
    have hL : (yGen i * f).coeff (yBasis i + α) =
        f.coeff α * (cocycleFactor n ζ (yBasis i) α : k) := by
      rw [yGen_def, monomialOne_def, mul_coeff_of_subset (Set.isPWO_singleton (yBasis i))
        f.isPWO_support (support_monomial_subset _ _) Set.Subset.rfl (yBasis i + α)]
      have hset :
          Finset.antidiagonal (Set.isPWO_singleton (yBasis i)) f.isPWO_support (yBasis i + α) =
            {(yBasis i, α)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
          Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨hu, _, hsum⟩ ↦ ⟨hu, add_left_cancel (hu ▸ hsum)⟩,
          by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hα, rfl⟩⟩
      rw [hset, Finset.sum_singleton, monomial_coeff_same, one_mul]
    have hR : (f * yGen i).coeff (yBasis i + α) = f.coeff α := by
      rw [yGen_def, monomialOne_def, mul_coeff_of_subset f.isPWO_support
        (Set.isPWO_singleton (yBasis i)) Set.Subset.rfl (support_monomial_subset _ _)
        (yBasis i + α)]
      have hset :
          Finset.antidiagonal f.isPWO_support (Set.isPWO_singleton (yBasis i)) (yBasis i + α) =
            {(α, yBasis i)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
          Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨_, hv, hsum⟩ ↦
            ⟨add_left_cancel (by rw [hv, add_comm u (yBasis i)] at hsum; exact hsum), hv⟩,
          by rintro ⟨rfl, rfl⟩; exact ⟨hα, rfl, add_comm _ _⟩⟩
      rw [hset, Finset.sum_singleton, monomial_coeff_same, cocycleFactor_yBasis_right,
        Units.val_one, mul_one, mul_one]
    exact ⟨hL, hR⟩
  have hx1 : (cocycleFactor n ζ α (xBasis i) : k) = 1 := by
    have hmul : f.coeff α * (cocycleFactor n ζ α (xBasis i) : k) = f.coeff α * 1 := by
      rw [mul_one, ← hx_eq.2, ← hx_eq.1, hx]
    exact mul_left_cancel₀ hα hmul
  have hy1 : (cocycleFactor n ζ (yBasis i) α : k) = 1 := by
    have hmul : f.coeff α * (cocycleFactor n ζ (yBasis i) α : k) = f.coeff α * 1 := by
      rw [mul_one, ← hy_eq.1, hy, hy_eq.2]
    exact mul_left_cancel₀ hα hmul
  have hprim := isPrimitiveRoot_zetaFactor hn hζ i
  have hcy : (zetaFactor n ζ i : k) ^ (-yExp α i) = 1 := by
    rw [← Units.val_zpow_eq_zpow_val, ← cocycleFactor_xBasis_right]
    exact hx1
  have hcx : (zetaFactor n ζ i : k) ^ (-xExp α i) = 1 := by
    rw [← Units.val_zpow_eq_zpow_val, ← cocycleFactor_yBasis_left]
    exact hy1
  have hdx : (n i : ℤ) ∣ xExp α i := dvd_neg.mp ((hprim.zpow_eq_one_iff_dvd (-xExp α i)).mp hcx)
  have hdy : (n i : ℤ) ∣ yExp α i := dvd_neg.mp ((hprim.zpow_eq_one_iff_dvd (-yExp α i)).mp hcy)
  exact ⟨hdx, hdy⟩

/-- Under $n_i > 0$ and $\zeta$ a primitive $\mathrm{lcm}(n)$-th root of unity, the center of
`IteratedLaurentDivAlg k n ζ` is exactly `IteratedLaurentCenter k n ζ hζ`. -/
theorem iteratedLaurentCenter_eq_center {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    IteratedLaurentCenter k n ζ (Units.ext (by simpa using hζ.pow_eq_one)) =
      Subalgebra.center k (IteratedLaurentDivAlg k n ζ) :=
  le_antisymm (iteratedLaurentCenter_le_center _) fun _ hf ↦
    mem_center_support_subset hn hζ hf

theorem inv_mem_iteratedLaurentCenter {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) {f : IteratedLaurentDivAlg k n ζ}
    (hf : f ∈ IteratedLaurentCenter k n ζ hζ) :
    f⁻¹ ∈ IteratedLaurentCenter k n ζ hζ := by
  by_cases hf0 : f = 0
  · subst hf0; simp [zero_mem]
  rw [inv_eq_of_ne_zero hf0]
  have hg_mem :
      monomial (-f.minSupp)
          ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ)) ∈
        IteratedLaurentCenter k n ζ hζ := by
    intro α hα
    have hα_eq : α = -f.minSupp := support_monomial_subset (-f.minSupp) _ hα
    subst hα_eq
    exact AddSubgroup.neg_mem _ (hf (minSupp_mem_support hf0))
  have hu_mem :
      (1 - f * monomial (-f.minSupp)
          ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ))) ∈
        IteratedLaurentCenter k n ζ hζ :=
    sub_mem (one_mem _) (mul_mem hf hg_mem)
  have hpow_mem : ∀ m : ℕ,
      (1 - f * monomial (-f.minSupp)
          ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ))) ^ m ∈
        IteratedLaurentCenter k n ζ hζ := fun m ↦ pow_mem hu_mem m
  refine mul_mem hg_mem fun α hα ↦ ?_
  rw [mem_support, neumannSum_coeff] at hα
  by_contra hnot
  apply hα
  exact finsum_eq_zero_of_forall_eq_zero fun m ↦ by
    by_contra hm
    exact hnot (hpow_mem m hm)

/-- Commutative `Ring` structure on `IteratedLaurentCenter k n ζ hζ`. -/
noncomputable instance instCommRingIteratedLaurentCenter {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    CommRing (IteratedLaurentCenter k n ζ hζ) :=
  { (inferInstance : Ring (IteratedLaurentCenter k n ζ hζ)) with
    mul_comm := fun a b ↦ Subtype.ext
      (Subalgebra.mem_center_iff.mp (iteratedLaurentCenter_le_center hζ a.2) b.1).symm }

/-- Commutative `Field` structure on `IteratedLaurentCenter k n ζ hζ`. -/
noncomputable instance instFieldIteratedLaurentCenter {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    Field (IteratedLaurentCenter k n ζ hζ) :=
  { (inferInstance : CommRing (IteratedLaurentCenter k n ζ hζ)) with
    inv := fun f ↦ ⟨(f.1)⁻¹, inv_mem_iteratedLaurentCenter hζ f.2⟩
    exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
    mul_inv_cancel := fun a ha ↦ Subtype.ext (mul_inv_cancel₀ fun h0 ↦ ha (Subtype.ext h0))
    inv_zero := Subtype.ext (inv_zero (G₀ := IteratedLaurentDivAlg k n ζ))
    nnqsmul := _
    qsmul := _ }

/-- Central `Algebra F D` where `F = IteratedLaurentCenter k n ζ hζ`. -/
noncomputable instance instAlgebraCenter {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    Algebra (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ) :=
  let φ : IteratedLaurentCenter k n ζ hζ →+* IteratedLaurentDivAlg k n ζ :=
    (IteratedLaurentCenter k n ζ hζ).val
  φ.toAlgebra' fun c d ↦
    (Subalgebra.mem_center_iff.mp (iteratedLaurentCenter_le_center hζ c.2) d).symm

instance instIsScalarTowerCenter {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    IsScalarTower k (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- When $n_i > 0$ and $\zeta$ is primitive of order $\mathrm{lcm}(n)$,
`IteratedLaurentDivAlg k n ζ` is central over `IteratedLaurentCenter k n ζ hζ`. -/
theorem isCentral_of_center {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    Algebra.IsCentral (IteratedLaurentCenter k n ζ (Units.ext (by simpa using hζ.pow_eq_one)))
      (IteratedLaurentDivAlg k n ζ) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hf_cent : f ∈ Subalgebra.center k (IteratedLaurentDivAlg k n ζ) := by
    rw [Subalgebra.mem_center_iff] at hf ⊢
    intro d
    exact hf d
  have hf_mem := mem_center_support_subset hn hζ hf_cent
  rw [Algebra.mem_bot]
  exact ⟨⟨f, hf_mem⟩, rfl⟩

/-- Reinterpret a commutative Hahn series over `(RlexIntVec r, k)` as an element of
`IteratedLaurentDivAlg k n ζ`. -/
def ofHahnSeries (n : Fin r → ℕ) (ζ : kˣ) (s : HahnSeries (RlexIntVec r) k) :
    IteratedLaurentDivAlg k n ζ where
  coeff := s.coeff
  isPWO_support' := s.isPWO_support

@[simp]
theorem ofHahnSeries_coeff (n : Fin r → ℕ) (ζ : kˣ) (s : HahnSeries (RlexIntVec r) k)
    (α : RlexIntVec r) :
    (ofHahnSeries n ζ s).coeff α = s.coeff α := rfl

@[simp]
theorem ofHahnSeries_support (n : Fin r → ℕ) (ζ : kˣ) (s : HahnSeries (RlexIntVec r) k) :
    (ofHahnSeries n ζ s).support = s.support := rfl

/-- Canonical `RingHom` from `HahnSeries (RlexIntVec r) k` to `IteratedLaurentCenter k n ζ hζ`
via exponent rescaling `scaleRlexOrderAddMonoidHom hn`. -/
noncomputable def hahnSeriesToCenterHom {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    HahnSeries (RlexIntVec r) k →+* IteratedLaurentCenter k n ζ hζ :=
  let sc := scaleRlexOrderAddMonoidHom hn
  let inj := (scaleRlexOrderAddMonoidHom_strictMono hn).injective
  let le_iff : ∀ a b : RlexIntVec r, sc a ≤ sc b ↔ a ≤ b := scaleRlex_le_iff hn
  { toFun := fun s ↦
      ⟨ofHahnSeries n ζ (HahnSeries.embDomainRingHom sc inj le_iff s),
        fun γ hγ ↦ by
          rw [mem_support, ofHahnSeries_coeff] at hγ
          have hmem : γ ∈ (HahnSeries.embDomainRingHom sc inj le_iff s).support := hγ
          obtain ⟨α, _, rfl⟩ := HahnSeries.support_embDomain_subset hmem
          exact (mem_range_scaleRlex_iff hn _).mp ⟨α, rfl⟩⟩
    map_one' := Subtype.ext <| by
      ext γ
      rw [ofHahnSeries_coeff, map_one, OneMemClass.coe_one]
      by_cases hγ : γ = 0 <;> simp [hγ]
    map_zero' := Subtype.ext <| by ext γ; simp
    map_add' := fun s t ↦ Subtype.ext <| by
      ext γ
      change (HahnSeries.embDomainRingHom sc inj le_iff (s + t)).coeff γ = _
      rw [map_add]; rfl
    map_mul' := fun s t ↦ Subtype.ext <| by
      ext γ
      rw [ofHahnSeries_coeff, map_mul, HahnSeries.coeff_mul, MulMemClass.coe_mul, mul_coeff]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
      rw [Finset.mem_antidiagonal, ofHahnSeries_support] at huv
      have hu_mem : u ∈ centerValueSubgroup n := by
        obtain ⟨α, _, rfl⟩ := HahnSeries.support_embDomain_subset huv.1
        exact (mem_range_scaleRlex_iff hn _).mp ⟨α, rfl⟩
      rw [cocycleFactor_eq_one_of_mem_centerValueSubgroup_left n ζ hu_mem hζ, Units.val_one,
        mul_one]
      rfl }

/-- Ring isomorphism between `IteratedLaurentCenter k n ζ hζ` and the commutative Hahn series
field `HahnSeries (RlexIntVec r) k` via the exponent rescaling `scaleRlexOrderAddMonoidHom`. -/
noncomputable def centerEquivHahnSeries {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    IteratedLaurentCenter k n ζ hζ ≃+* HahnSeries (RlexIntVec r) k :=
  let sc := scaleRlexOrderAddMonoidHom hn
  let emb := scaleRlexOrderEmbedding hn
  RingEquiv.symm <| RingEquiv.ofBijective (hahnSeriesToCenterHom hn hζ)
    ⟨fun s t hst ↦ by
      ext α
      have h1 := congrArg (fun f : IteratedLaurentCenter k n ζ hζ ↦ f.1.coeff (sc α)) hst
      change (HahnSeries.embDomain emb s).coeff (emb α) =
        (HahnSeries.embDomain emb t).coeff (emb α) at h1
      simpa [HahnSeries.embDomain_coeff] using h1,
    fun f ↦ by
      refine ⟨⟨fun α ↦ f.1.coeff (sc α), by
        rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
        intro s hs
        obtain ⟨a, b, hab, hle⟩ := f.1.isPWO_support.exists_lt (f := sc ∘ s) hs
        exact ⟨a, b, hab, (scaleRlex_le_iff hn (s a) (s b)).mp hle⟩⟩, ?_⟩
      apply Subtype.ext; ext γ
      change (HahnSeries.embDomain emb _).coeff γ = f.1.coeff γ
      by_cases hγ : γ ∈ Set.range emb
      · obtain ⟨α, rfl⟩ := hγ
        exact HahnSeries.embDomain_coeff
      · rw [HahnSeries.embDomain_of_notMem_range hγ]
        by_contra hne
        exact hγ ((mem_range_scaleRlex_iff hn γ).mpr (f.2 (Ne.symm hne)))⟩

@[simp]
theorem hahnSeriesToCenterHom_coeff {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1)
    (s : HahnSeries (RlexIntVec r) k) (α : RlexIntVec r) :
    (hahnSeriesToCenterHom hn hζ s).1.coeff (scaleRlexOrderAddMonoidHom hn α) = s.coeff α := by
  change (HahnSeries.embDomain (scaleRlexOrderEmbedding hn) s).coeff
    (scaleRlexOrderEmbedding hn α) = s.coeff α
  exact HahnSeries.embDomain_coeff

@[simp]
theorem centerEquivHahnSeries_apply {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1)
    (f : IteratedLaurentCenter k n ζ hζ) (α : RlexIntVec r) :
    (centerEquivHahnSeries hn hζ f).coeff α = f.1.coeff (scaleRlexOrderAddMonoidHom hn α) := by
  have h : hahnSeriesToCenterHom hn hζ (centerEquivHahnSeries hn hζ f) = f :=
    (centerEquivHahnSeries hn hζ).symm_apply_apply f
  calc
    (centerEquivHahnSeries hn hζ f).coeff α
      = (hahnSeriesToCenterHom hn hζ (centerEquivHahnSeries hn hζ f)).1.coeff
          (scaleRlexOrderAddMonoidHom hn α) := (hahnSeriesToCenterHom_coeff hn hζ _ α).symm
    _ = f.1.coeff (scaleRlexOrderAddMonoidHom hn α) := by rw [h]

end CenterSubalgebra

section HenselianResidueDegreeQuotient

variable {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}

/-- Under `centerEquivHahnSeries`, the restricted valuation `restrictAddVal` on
`IteratedLaurentCenter` corresponds to `HahnSeries.addVal` composed with
`scaleRlexOrderAddMonoidHom`. -/
theorem restrictAddVal_centerEquivHahnSeries (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1)
    (f : IteratedLaurentCenter k n ζ hζ) :
    restrictAddVal (IteratedLaurentCenter k n ζ hζ) (minSuppVal (k := k) (n := n) (ζ := ζ)) f =
      WithTop.map (scaleRlexOrderAddMonoidHom hn)
        (HahnSeries.addVal (RlexIntVec r) k (centerEquivHahnSeries hn hζ f)) := by
  by_cases hf : f = 0
  · subst hf
    rw [AddValuation.map_zero, map_zero, AddValuation.map_zero, WithTop.map_top]
  have hf1 : (f : IteratedLaurentDivAlg k n ζ) ≠ 0 := fun h0 ↦ hf (Subtype.ext h0)
  have hcf : centerEquivHahnSeries hn hζ f ≠ 0 := by
    intro h0; apply hf; exact (centerEquivHahnSeries hn hζ).injective (by simpa using h0)
  rw [restrictAddVal_apply]
  change minSuppVal f.1 = _
  rw [minSuppVal_of_ne_zero hf1, HahnSeries.addVal_apply_of_ne hcf, WithTop.map_coe,
    WithTop.coe_eq_coe]
  have hmin_mem : f.1.minSupp ∈ centerValueSubgroup n := f.2 (minSupp_mem_support hf1)
  obtain ⟨α, hα⟩ := (mem_range_scaleRlex_iff hn f.1.minSupp).mpr hmin_mem
  have hα_mem : α ∈ (centerEquivHahnSeries hn hζ f).support := by
    rw [HahnSeries.mem_support, centerEquivHahnSeries_apply, hα]
    exact coeff_minSupp_ne_zero hf1
  have hle : (centerEquivHahnSeries hn hζ f).order ≤ α :=
    HahnSeries.order_le_of_coeff_ne_zero hα_mem
  have hge : α ≤ (centerEquivHahnSeries hn hζ f).order := by
    rw [← scaleRlex_le_iff hn, hα]
    refine minSupp_le_of_mem_support ?_
    rw [mem_support, ← centerEquivHahnSeries_apply hn hζ f]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hcf
  rw [le_antisymm hle hge, hα]

/-- The valuation subring of `restrictAddVal F minSuppVal` on `F = IteratedLaurentCenter k n ζ hζ`
is isomorphic to `HahnSeries.nonnegSubring (RlexIntVec r) k`, hence is a Henselian local ring. -/
theorem henselianLocalRing_centerValuation (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    HenselianLocalRing
      (centerValuationSubring (IteratedLaurentCenter k n ζ hζ)
        (minSuppVal (k := k) (n := n) (ζ := ζ))) := by
  let e := centerEquivHahnSeries hn hζ
  let φ : HahnSeries.nonnegSubring (RlexIntVec r) k →+*
      centerValuationSubring (IteratedLaurentCenter k n ζ hζ)
        (minSuppVal (k := k) (n := n) (ζ := ζ)) :=
    { toFun := fun s ↦ ⟨e.symm s.1, by
        rw [mem_centerValuationSubring_iff, ← restrictAddVal_apply (IteratedLaurentCenter k n ζ hζ),
          restrictAddVal_centerEquivHahnSeries hn hζ, RingEquiv.apply_symm_apply,
          HahnSeries.addVal_apply]
        have hs : 0 ≤ s.1.orderTop := s.2
        cases hord : s.1.orderTop with
        | top => simp
        | coe α =>
          rw [hord, WithTop.coe_nonneg] at hs
          rw [WithTop.map_coe, WithTop.coe_nonneg]
          exact (scaleRlexOrderAddMonoidHom hn).map_zero ▸
            (scaleRlexOrderAddMonoidHom hn).monotone' hs⟩
      map_one' := Subtype.ext (map_one e.symm)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e.symm a.1 b.1)
      map_zero' := Subtype.ext (map_zero e.symm)
      map_add' := fun a b ↦ Subtype.ext (map_add e.symm a.1 b.1) }
  have hsurj : Function.Surjective φ := by
    intro f
    have hf : e f.1 ∈ HahnSeries.nonnegSubring (RlexIntVec r) k := by
      have hf2 := f.2
      rw [mem_centerValuationSubring_iff, ← restrictAddVal_apply (IteratedLaurentCenter k n ζ hζ),
        restrictAddVal_centerEquivHahnSeries hn hζ, HahnSeries.addVal_apply] at hf2
      change 0 ≤ (e f.1).orderTop
      cases hord : (e f.1).orderTop with
      | top => simp
      | coe α =>
        rw [hord, WithTop.map_coe, WithTop.coe_nonneg] at hf2
        have hf2' : scaleRlexOrderAddMonoidHom hn 0 ≤ scaleRlexOrderAddMonoidHom hn α := by
          simpa only [map_zero] using hf2
        rwa [scaleRlex_le_iff hn, ← WithTop.coe_nonneg] at hf2'
    refine ⟨⟨e f.1, hf⟩, Subtype.ext (e.symm_apply_apply f.1)⟩
  have _ : HenselianLocalRing (HahnSeries.nonnegSubring (RlexIntVec r) k) := inferInstance
  exact RingHom.henselianLocalRing_of_surjective φ hsurj

/-- `IsHenselianValuedField (restrictAddVal F minSuppVal)` on `F = IteratedLaurentCenter`. -/
theorem isHenselianValuedField_centerValuation (hn : ∀ i, 0 < n i)
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    IsHenselianValuedField
      (restrictAddVal (IteratedLaurentCenter k n ζ hζ)
        (minSuppVal (k := k) (n := n) (ζ := ζ))) := by
  rw [isHenselianValuedField_iff_henselianLocalRing]
  exact henselianLocalRing_centerValuation hn hζ

/-- Residue field of the center $F$ is isomorphic to $k$. -/
noncomputable def residueFieldCenterEquiv (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    IsLocalRing.ResidueField
      (centerValuationSubring (IteratedLaurentCenter k n ζ hζ)
        (minSuppVal (k := k) (n := n) (ζ := ζ))) ≃+* k := by
  let e := centerEquivHahnSeries hn hζ
  let eO : centerValuationSubring (IteratedLaurentCenter k n ζ hζ)
        (minSuppVal (k := k) (n := n) (ζ := ζ)) ≃+*
      HahnSeries.nonnegSubring (RlexIntVec r) k :=
    { toFun := fun f ↦ ⟨e f.1, by
        have hf2 := f.2
        rw [mem_centerValuationSubring_iff, ← restrictAddVal_apply (IteratedLaurentCenter k n ζ hζ),
          restrictAddVal_centerEquivHahnSeries hn hζ, HahnSeries.addVal_apply] at hf2
        change 0 ≤ (e f.1).orderTop
        cases hord : (e f.1).orderTop with
        | top => simp
        | coe α =>
          rw [hord, WithTop.map_coe, WithTop.coe_nonneg] at hf2
          have hf2' : scaleRlexOrderAddMonoidHom hn 0 ≤ scaleRlexOrderAddMonoidHom hn α := by
            simpa only [map_zero] using hf2
          rwa [scaleRlex_le_iff hn, ← WithTop.coe_nonneg] at hf2'⟩
      invFun := fun s ↦ ⟨e.symm s.1, by
        rw [mem_centerValuationSubring_iff, ← restrictAddVal_apply (IteratedLaurentCenter k n ζ hζ),
          restrictAddVal_centerEquivHahnSeries hn hζ, RingEquiv.apply_symm_apply,
          HahnSeries.addVal_apply]
        have hs : 0 ≤ s.1.orderTop := s.2
        cases hord : s.1.orderTop with
        | top => simp
        | coe α =>
          rw [hord, WithTop.coe_nonneg] at hs
          rw [WithTop.map_coe, WithTop.coe_nonneg]
          exact (scaleRlexOrderAddMonoidHom hn).map_zero ▸
            (scaleRlexOrderAddMonoidHom hn).monotone' hs⟩
      left_inv := fun f ↦ Subtype.ext (e.symm_apply_apply f.1)
      right_inv := fun s ↦ Subtype.ext (e.apply_symm_apply s.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul e a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add e a.1 b.1) }
  exact (IsLocalRing.ResidueField.mapEquiv eO).trans
    (HahnSeries.residueFieldNonnegSubringEquivField (RlexIntVec r) k)

/-- Explicit finite box index set `∀ i : Fin r, Fin (n i) × Fin (n i)` for the $F$-basis
`{x_1^{i_1} y_1^{j_1} ⋯ x_r^{i_r} y_r^{j_r} : 0 ≤ i_l, j_l < n_l}`. -/
def monomialBoxVec (p : ∀ i : Fin r, Fin (n i) × Fin (n i)) : RlexIntVec r :=
  rlexOfPair fun i ↦ ((p i).1.1, (p i).2.1)

theorem monomialBoxVec_injective : Function.Injective (monomialBoxVec (n := n)) := by
  intro p q h
  ext i
  · exact Int.ofNat.inj (by simpa [monomialBoxVec] using congrArg (fun γ ↦ xExp γ i) h)
  · exact Int.ofNat.inj (by simpa [monomialBoxVec] using congrArg (fun γ ↦ yExp γ i) h)

/-- Quotient/remainder decomposition of `α : RlexIntVec r` modulo `centerValueSubgroup n`:
every `α` writes uniquely as `β + monomialBoxVec p` with `β ∈ centerValueSubgroup n`. -/
theorem existsUnique_center_add_monomialBoxVec (hn : ∀ i, 0 < n i) (α : RlexIntVec r) :
    ∃! p : ∀ i : Fin r, Fin (n i) × Fin (n i),
      α - monomialBoxVec p ∈ centerValueSubgroup n := by
  let p₀ : ∀ i : Fin r, Fin (n i) × Fin (n i) := fun i ↦
    (⟨(xExp α i % (n i : ℤ)).toNat, by
        have hpos : (0 : ℤ) < n i := Int.natCast_pos.mpr (hn i)
        have hmod := Int.emod_lt_of_pos (xExp α i) hpos
        have hnn := Int.emod_nonneg (xExp α i) hpos.ne'
        omega⟩,
     ⟨(yExp α i % (n i : ℤ)).toNat, by
        have hpos : (0 : ℤ) < n i := Int.natCast_pos.mpr (hn i)
        have hmod := Int.emod_lt_of_pos (yExp α i) hpos
        have hnn := Int.emod_nonneg (yExp α i) hpos.ne'
        omega⟩)
  refine ⟨p₀, fun i ↦ ?_, fun p hp ↦ ?_⟩
  · have hpos : (0 : ℤ) < n i := Int.natCast_pos.mpr (hn i)
    have hnx : ((p₀ i).1.1 : ℤ) = xExp α i % (n i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    have hny : ((p₀ i).2.1 : ℤ) = yExp α i % (n i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
    constructor
    · refine ⟨xExp α i / (n i : ℤ), ?_⟩
      simp only [xExp_sub, monomialBoxVec, xExp_rlexOfPair, hnx]
      have hdiv := Int.mul_ediv_add_emod (xExp α i) (n i : ℤ)
      omega
    · refine ⟨yExp α i / (n i : ℤ), ?_⟩
      simp only [yExp_sub, monomialBoxVec, yExp_rlexOfPair, hny]
      have hdiv := Int.mul_ediv_add_emod (yExp α i) (n i : ℤ)
      omega
  · ext i
    · have h1 : (n i : ℤ) ∣ xExp α i - ((p i).1.1 : ℤ) := by
        simpa [monomialBoxVec] using (hp i).1
      have hmod : ((p i).1.1 : ℤ) % (n i : ℤ) = xExp α i % (n i : ℤ) :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)).symm
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (p i).1.2)] at hmod
      have hpos : (0 : ℤ) < n i := Int.natCast_pos.mpr (hn i)
      have hnx : ((p₀ i).1.1 : ℤ) = xExp α i % (n i : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
      exact Int.ofNat.inj (hmod.trans hnx.symm)
    · have h1 : (n i : ℤ) ∣ yExp α i - ((p i).2.1 : ℤ) := by
        simpa [monomialBoxVec] using (hp i).2
      have hmod : ((p i).2.1 : ℤ) % (n i : ℤ) = yExp α i % (n i : ℤ) :=
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h1)).symm
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (p i).2.2)] at hmod
      have hpos : (0 : ℤ) < n i := Int.natCast_pos.mpr (hn i)
      have hny : ((p₀ i).2.1 : ℤ) = yExp α i % (n i : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
      exact Int.ofNat.inj (hmod.trans hny.symm)

private lemma center_smul_monomialOne_coeff {n : Fin r → ℕ} {ζ : kˣ}
    (hζ : ζ ^ Finset.univ.lcm n = 1) (c : IteratedLaurentCenter k n ζ hζ)
    (α γ : RlexIntVec r) :
    (c • (monomialOne α : IteratedLaurentDivAlg k n ζ)).coeff γ = c.1.coeff (γ - α) := by
  change (c.1 * monomial α 1).coeff γ = c.1.coeff (γ - α)
  rw [mul_coeff_of_subset c.1.isPWO_support (Set.isPWO_singleton α) Set.Subset.rfl
    (support_monomial_subset α 1) γ]
  by_cases hc : c.1.coeff (γ - α) = 0
  · rw [hc]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support] at huv
    rcases huv with ⟨hu, hv_eq, hsum⟩
    have hu_eq : u = γ - α := eq_sub_of_add_eq (hv_eq ▸ hsum)
    exact absurd (hu_eq ▸ hc) hu
  · have hset :
        Finset.antidiagonal c.1.isPWO_support (Set.isPWO_singleton α) γ = {(γ - α, α)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support, Finset.mem_singleton,
        Prod.ext_iff]
      exact ⟨fun ⟨_, hv, hsum⟩ ↦ ⟨eq_sub_of_add_eq (hv ▸ hsum), hv⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨hc, rfl, sub_add_cancel _ _⟩⟩
    rw [hset, Finset.sum_singleton, monomial_coeff_same, mul_one]
    have hmem : γ - α ∈ centerValueSubgroup n := c.2 hc
    rw [cocycleFactor_eq_one_of_mem_centerValueSubgroup_left n ζ hmem hζ, Units.val_one, mul_one]

/-- Explicit $F$-basis `{monomialOne (monomialBoxVec p)}` of `IteratedLaurentDivAlg k n ζ` over
`F = IteratedLaurentCenter k n ζ hζ`. -/
noncomputable def monomialOneBasis (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    Module.Basis (∀ i : Fin r, Fin (n i) × Fin (n i)) (IteratedLaurentCenter k n ζ hζ)
      (IteratedLaurentDivAlg k n ζ) :=
  Module.Basis.mk
    (v := fun p ↦ (monomialOne (monomialBoxVec p) : IteratedLaurentDivAlg k n ζ))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      by_contra hcp
      have hc_ne : (c p).1 ≠ 0 := fun h0 ↦ hcp (Subtype.ext h0)
      obtain ⟨β, hβ⟩ := support_nonempty_iff.mpr hc_ne
      have hβ_mem : β ∈ centerValueSubgroup n := (c p).2 hβ
      let γ := β + monomialBoxVec p
      have hcoeff : (∑ q, c q • (monomialOne (monomialBoxVec q) :
          IteratedLaurentDivAlg k n ζ)).coeff γ = (c p).1.coeff β := by
        have hsum_coeff :
            (∑ q, c q • (monomialOne (monomialBoxVec q) :
              IteratedLaurentDivAlg k n ζ)).coeff γ =
              ∑ q, (c q • (monomialOne (monomialBoxVec q) :
                IteratedLaurentDivAlg k n ζ)).coeff γ := by
          clear hβ hβ_mem hc hc_ne
          induction (Finset.univ : Finset (∀ i : Fin r, Fin (n i) × Fin (n i)))
              using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_coeff, Finset.sum_eq_single p]
        · rw [center_smul_monomialOne_coeff hζ, add_sub_cancel_right]
        · intro q _ hqp
          rw [center_smul_monomialOne_coeff hζ]
          by_contra hne
          have hq_mem : γ - monomialBoxVec q ∈ centerValueSubgroup n := (c q).2 hne
          have hp_mem : γ - monomialBoxVec p ∈ centerValueSubgroup n := by
            simpa [γ] using hβ_mem
          exact hqp ((existsUnique_center_add_monomialBoxVec hn γ).unique hq_mem hp_mem)
        · intro hp_mem; exact absurd (Finset.mem_univ p) hp_mem
      have h0 : (∑ q, c q • (monomialOne (monomialBoxVec q) :
          IteratedLaurentDivAlg k n ζ)).coeff γ = 0 := by rw [hc, zero_coeff]
      exact hβ (h0.symm.trans hcoeff).symm)
    (by
      classical
      intro f _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun p ↦ ⟨{
        coeff := fun β ↦ if β ∈ centerValueSubgroup n then f.coeff (β + monomialBoxVec p) else 0
        isPWO_support' := by
          refine ((f.isPWO_support.image_of_monotone (f := fun a ↦ a - monomialBoxVec p)
            (fun a b hab ↦ sub_le_sub_right hab (monomialBoxVec p)))).mono ?_
          intro β hβ
          rw [Function.mem_support] at hβ
          by_cases hmem : β ∈ centerValueSubgroup n
          · refine ⟨β + monomialBoxVec p, ?_, add_sub_cancel_right _ _⟩
            change f.coeff (β + monomialBoxVec p) ≠ 0
            rwa [ite_eq_left hmem] at hβ
          · exact absurd (ite_eq_right hmem) hβ },
        fun β hβ ↦ by by_contra hnot; exact hβ (ite_eq_right hnot)⟩, ?_⟩
      ext γ
      have hsum_coeff : ∀ (s : Finset (∀ i : Fin r, Fin (n i) × Fin (n i)))
          (g : (∀ i : Fin r, Fin (n i) × Fin (n i)) → IteratedLaurentDivAlg k n ζ),
          (∑ q ∈ s, g q).coeff γ = ∑ q ∈ s, (g q).coeff γ := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hsum_coeff]
      obtain ⟨p₀, hp₀, hp₀_uniq⟩ := existsUnique_center_add_monomialBoxVec hn γ
      rw [Finset.sum_eq_single p₀]
      · rw [center_smul_monomialOne_coeff hζ]
        change (if γ - monomialBoxVec p₀ ∈ centerValueSubgroup n then
          f.coeff (γ - monomialBoxVec p₀ + monomialBoxVec p₀) else 0) = f.coeff γ
        rw [ite_eq_left hp₀, sub_add_cancel]
      · intro q _ hqp
        rw [center_smul_monomialOne_coeff hζ]
        change (if γ - monomialBoxVec q ∈ centerValueSubgroup n then
          f.coeff (γ - monomialBoxVec q + monomialBoxVec q) else 0) = 0
        have hnot : γ - monomialBoxVec q ∉ centerValueSubgroup n :=
          fun hq ↦ hqp (hp₀_uniq q hq)
        exact ite_eq_right hnot
      · intro hp₀_mem; exact absurd (Finset.mem_univ p₀) hp₀_mem)

/-- The $F$-dimension of $\Delta_{2r}(k; n_1, \dots, n_r)$ is $(\prod_{i=1}^r n_i)^2$. -/
theorem finrank_iteratedLaurentDivAlg (hn : ∀ i, 0 < n i) (hζ : ζ ^ Finset.univ.lcm n = 1) :
    Module.finrank (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ) =
      (∏ i : Fin r, n i) ^ 2 := by
  rw [Module.finrank_eq_card_basis (monomialOneBasis hn hζ), Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq, Finset.prod_pow]

/-- `IteratedLaurentDivAlg k n ζ` is finite-dimensional over `IteratedLaurentCenter k n ζ hζ`. -/
theorem finiteDimensional_iteratedLaurentDivAlg (hn : ∀ i, 0 < n i)
    (hζ : ζ ^ Finset.univ.lcm n = 1) :
    @FiniteDimensional (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ)
      (inferInstance : DivisionRing (IteratedLaurentCenter k n ζ hζ))
      (inferInstance : Ring (IteratedLaurentDivAlg k n ζ)).toAddCommGroup
      Algebra.toModule := by
  classical
  let b := monomialOneBasis hn hζ
  let _ : Module (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ) :=
    Algebra.toModule
  change Module.Finite (IteratedLaurentCenter k n ζ hζ) (IteratedLaurentDivAlg k n ζ)
  rw [Module.finite_def]
  refine ⟨Finset.univ.image b, ?_⟩
  rw [eq_top_iff]
  intro f _
  let g : (∀ i : Fin r, Fin (n i) × Fin (n i)) → IteratedLaurentCenter k n ζ hζ :=
    fun p ↦ b.repr f p
  have hf_sum : f = ∑ p : ∀ i : Fin r, Fin (n i) × Fin (n i),
      (g p : IteratedLaurentDivAlg k n ζ) * b p := by
    have h := (b.sum_repr f).symm
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ rfl)
  have hsmul : ∀ p, (g p : IteratedLaurentDivAlg k n ζ) * b p = g p • b p :=
    fun p ↦ (Algebra.smul_def (g p) (b p)).symm
  rw [hf_sum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rw [hsmul p]
  exact Submodule.smul_mem _ (g p)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ p))))

/-- The degree of $\Delta_{2r}(k; n_1, \dots, n_r)$ over $F$ is $\prod_{i=1}^r n_i$. -/
theorem deg_iteratedLaurentDivAlg (hn : ∀ i, 0 < n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    TauCeti.Algebra.deg
      (IteratedLaurentCenter k n ζ (Units.ext (by simpa using hζ.pow_eq_one)))
      (IteratedLaurentDivAlg k n ζ) = ∏ i : Fin r, n i :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq (finrank_iteratedLaurentDivAlg hn _)

/-- The Schur index of $\Delta_{2r}(k; n_1, \dots, n_r)$ over $F$ is $\prod_{i=1}^r n_i$. -/
theorem index_iteratedLaurentDivAlg (hn : ∀ i, 0 < n i)
    (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) :
    @TauCeti.Algebra.index
      (IteratedLaurentCenter k n ζ (Units.ext (by simpa using hζ.pow_eq_one)))
      _ (IteratedLaurentDivAlg k n ζ) _ _
      (isCentral_of_center hn hζ) inferInstance
      (finiteDimensional_iteratedLaurentDivAlg hn _) = ∏ i : Fin r, n i := by
  let hζu : ζ ^ Finset.univ.lcm n = 1 := Units.ext (by simpa using hζ.pow_eq_one)
  have _ : Algebra.IsCentral (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    isCentral_of_center hn hζ
  have _ : FiniteDimensional (IteratedLaurentCenter k n ζ hζu) (IteratedLaurentDivAlg k n ζ) :=
    finiteDimensional_iteratedLaurentDivAlg hn _
  exact (@TauCeti.Algebra.index_eq_deg_of_divisionRing
    (IteratedLaurentCenter k n ζ hζu) _ (IteratedLaurentDivAlg k n ζ)
    (inferInstance : DivisionRing (IteratedLaurentDivAlg k n ζ)) _
    (isCentral_of_center hn hζ)
    (finiteDimensional_iteratedLaurentDivAlg hn _)).trans
      (deg_iteratedLaurentDivAlg hn hζ)

/-- Additive isomorphism $\Gamma_D / \Gamma_F \simeq+ \prod_{i=1}^r (\mathbb{Z}/n_i\mathbb{Z} \times
\mathbb{Z}/n_i\mathbb{Z})$ matching line 209. -/
noncomputable def valueGroupQuotientEquiv (n : Fin r → ℕ) (hn : ∀ i, 0 < n i) :
    (RlexIntVec r ⧸ centerValueSubgroup n) ≃+
      ∀ i : Fin r, ZMod (n i) × ZMod (n i) :=
  let _ : ∀ i, NeZero (n i) := fun i ↦ ⟨(hn i).ne'⟩
  let φ : RlexIntVec r →+ ∀ i : Fin r, ZMod (n i) × ZMod (n i) :=
    { toFun := fun α i ↦ ((xExp α i : ZMod (n i)), (yExp α i : ZMod (n i)))
      map_zero' := by ext i <;> simp
      map_add' := fun α β ↦ by ext i <;> simp }
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext α
    rw [AddMonoidHom.mem_ker, funext_iff]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, mem_centerValueSubgroup_iff])).symm.trans <|
    QuotientAddGroup.quotientKerEquivOfSurjective φ
      (fun f ↦ by
        refine ⟨rlexOfPair fun i ↦ ((f i).1.val, (f i).2.val), ?_⟩
        ext i
        · dsimp [φ]
          rw [xExp_rlexOfPair, Int.cast_natCast, ZMod.natCast_zmod_val]
        · dsimp [φ]
          rw [yExp_rlexOfPair, Int.cast_natCast, ZMod.natCast_zmod_val])

end HenselianResidueDegreeQuotient

end IteratedLaurentDivAlg

end Papers.arxiv_2408_12711
