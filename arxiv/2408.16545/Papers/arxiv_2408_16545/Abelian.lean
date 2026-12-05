module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Carmine Monetta, "On
   neighborhoods in the enhanced power graph associated with a finite group", arXiv:2408.16545,
   https://arxiv.org/abs/2408.16545. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import Papers.arxiv_2408_16545.Defs
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Maximum Cyclic Neighborhood Sizes for Abelian `p`-Groups

Computation and characterization of the maximum closed neighborhood size `n_G` in the enhanced
power graph for finite cyclic groups, finite `p`-groups of exponent `p`, and finite abelian
`p`-groups, together with the sharpness identity for `C_{p^2} × C_p`, formalized under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_natCard_of_isCyclic`: for any
  nontrivial finite cyclic group `G`, `n_G = |G|`.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic`: for any
  nontrivial finite cyclic group `G`, `n_G = exp(G)`.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime`: for any
  finite `p`-group `G` of exponent `p`, `n_G = p`.
- `Papers.arxiv_2408_16545.le_maxCyclicNeighborhoodSize_prod_prime_pow_prime`: for any prime
  `p` and `α ≥ 2`, `p^(α+1) - p^α + p^(α-1) ≤ n_{C_{p^α} × C_p}`.
- `Papers.arxiv_2408_16545.le_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian` and
  `Papers.arxiv_2408_16545.exponent_lt_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian`: for
  any non-cyclic finite abelian `p`-group `G` of exponent `p^α` (`α ≥ 2`),
  `p^(α+1) - p^α + p^(α-1) ≤ n_G` and hence `exp(G) < n_G`.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_eq_exponent_iff_of_abelian`: a nontrivial
  finite abelian `p`-group `G` satisfies `n_G = exp(G)` if and only if `G` is cyclic or
  elementary abelian.
- `Papers.arxiv_2408_16545.maxCyclicNeighborhoodSize_prod_prime_sq_prime`: sharpness identity
  `n_{C_{p^2} × C_p} = p^3 - p^2 + p`.

## Source correspondence

Formalized from Mark L. Lewis and Carmine Monetta, *On neighborhoods in the enhanced power graph
associated with a finite group* (`arXiv:2408.16545`):

- Section `I`, remark following Proposition `pro:nG`: sharpness identity for `C_{p^2} × C_p`.
- Section `C`, Subsection *Abelian `p`-groups*: Lemma `lem:cyclic`, Lemma `lem:elabel`,
  Lemma `lem:noncyc`, and Proposition `prop:abelian`.
-/

namespace Papers.arxiv_2408_16545

public section

/-! ### Cyclic groups and `p`-groups of exponent `p` -/

section CyclicAndPrimeExponent

variable {G : Type*} [Group G]

/-- In any nontrivial finite cyclic group `G`, the maximum closed cyclic neighborhood size equals
`|G|`. -/
theorem maxCyclicNeighborhoodSize_eq_natCard_of_isCyclic [Finite G] [Nontrivial G] [IsCyclic G] :
    maxCyclicNeighborhoodSize G = Nat.card G := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  have hx1 : x ≠ 1 := by
    intro h
    obtain ⟨y, hy⟩ := exists_ne (1 : G)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx y)
    rw [h, one_zpow] at hk
    exact hy hk.symm
  have huniv : cyclicNeighborhood x = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ zpowers_subset_cyclicNeighborhood x (hx y)
  refine le_antisymm maxCyclicNeighborhoodSize_le_natCard ?_
  rw [← Set.ncard_univ G, ← huniv]
  exact ncard_cyclicNeighborhood_le_max hx1

/-- In any nontrivial finite cyclic group `G`, the maximum closed cyclic neighborhood size equals
`exp(G)`. -/
theorem maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic [Finite G] [Nontrivial G] [IsCyclic G] :
    maxCyclicNeighborhoodSize G = Monoid.exponent G := by
  rw [maxCyclicNeighborhoodSize_eq_natCard_of_isCyclic]
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  have htop : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx y
  have hord : orderOf x = Nat.card G := by
    rw [← Nat.card_zpowers, htop]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
  · exact Group.exponent_dvd_nat_card

private lemma mem_zpowers_of_mem_zpowers_of_orderOf_eq [Finite G] {a b : G}
    (hab : a ∈ Subgroup.zpowers b) (hord : orderOf a = orderOf b) :
    b ∈ Subgroup.zpowers a := by
  have hle : (Subgroup.zpowers a : Set G) ⊆ (Subgroup.zpowers b : Set G) :=
    Subgroup.zpowers_le.mpr hab
  have hcard : (Subgroup.zpowers b : Set G).ncard ≤ (Subgroup.zpowers a : Set G).ncard := by
    have ha : (Subgroup.zpowers a : Set G).ncard = orderOf a :=
      (Nat.card_coe_set_eq (Subgroup.zpowers a : Set G)).symm.trans (Nat.card_zpowers a)
    have hb : (Subgroup.zpowers b : Set G).ncard = orderOf b :=
      (Nat.card_coe_set_eq (Subgroup.zpowers b : Set G)).symm.trans (Nat.card_zpowers b)
    rw [ha, hb, hord]
  have heq : (Subgroup.zpowers a : Set G) = (Subgroup.zpowers b : Set G) :=
    Set.eq_of_subset_of_ncard_le hle hcard (Set.toFinite _)
  change b ∈ (Subgroup.zpowers a : Set G)
  rw [heq]
  exact Subgroup.mem_zpowers b

/-- In any finite `p`-group `G` of exponent `p`, the maximum closed cyclic neighborhood size
equals `p`. -/
theorem maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hexp : Monoid.exponent G = p) :
    maxCyclicNeighborhoodSize G = p := by
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : Monoid.exponent G = 1 :=
      Nat.dvd_one.mp (Monoid.exponent_dvd_of_forall_pow_eq_one (n := 1) fun g ↦ by
        rw [pow_one]
        exact Subsingleton.elim g 1)
    exact hp.ne_one (hexp.symm.trans h1)
  have hge : p ≤ maxCyclicNeighborhoodSize G := by
    rw [← hexp]
    exact exponent_le_maxCyclicNeighborhoodSize hp hG
  have hle : maxCyclicNeighborhoodSize G ≤ p := by
    refine maxCyclicNeighborhoodSize_le_iff.mpr fun x hx ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    have hxpow : x ^ p = 1 := by
      rw [← hexp]
      exact Monoid.pow_exponent_eq_one x
    have hxord : orderOf x = p := orderOf_eq_prime hxpow hx
    have hsub : cyclicNeighborhood x ⊆ (Subgroup.zpowers x : Set G) := by
      intro y hy
      by_cases hy1 : y = 1
      · rw [hy1]
        exact one_mem _
      · have hxy : x ∈ Subgroup.zpowers y :=
          (mem_cyclicNeighborhood_of_orderOf_eq_prime hp hG hxord hy1).mp hy
        have hypow : y ^ p = 1 := by
          rw [← hexp]
          exact Monoid.pow_exponent_eq_one y
        have hyord : orderOf y = p := orderOf_eq_prime hypow hy1
        exact mem_zpowers_of_mem_zpowers_of_orderOf_eq hxy (hxord.trans hyord.symm)
    calc
      (cyclicNeighborhood x).ncard ≤ (Subgroup.zpowers x : Set G).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Nat.card (Subgroup.zpowers x) := (Nat.card_coe_set_eq _).symm
      _ = orderOf x := Nat.card_zpowers x
      _ = p := hxord
  exact le_antisymm hle hge

end CyclicAndPrimeExponent

/-! ### Concrete lower bound on `C_{p^α} × C_p` -/

section ConcreteProductLowerBound

private lemma pow_eq_one_multiplicative_zmod (n : ℕ) (x : Multiplicative (ZMod n)) :
    x ^ n = 1 := by
  rw [← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]

private lemma natCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma ncard_dvd_val_multiplicative_zmod_pow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    ({a : Multiplicative (ZMod (p ^ α)) | p ∣ (Multiplicative.toAdd a).val} : Set _).ncard =
      p ^ (α - 1) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hpow : p * p ^ (α - 1) = p ^ α := by
    rw [← pow_succ', Nat.sub_add_cancel hα]
  let f : Fin (p ^ (α - 1)) → Multiplicative (ZMod (p ^ α)) :=
    fun m ↦ Multiplicative.ofAdd ((p * m.1 : ℕ) : ZMod (p ^ α))
  have hf_val : ∀ m : Fin (p ^ (α - 1)), (Multiplicative.toAdd (f m)).val = p * m.1 := by
    intro m
    have hlt : p * m.1 < p ^ α := by
      rw [← hpow]
      exact Nat.mul_lt_mul_of_pos_left m.2 hp.pos
    simpa [f] using ZMod.val_natCast_of_lt hlt
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have hval : p * m₁.1 = p * m₂.1 := by
      rw [← hf_val m₁, ← hf_val m₂, h]
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hval)
  have hrange :
      Set.range f =
        {a : Multiplicative (ZMod (p ^ α)) | p ∣ (Multiplicative.toAdd a).val} := by
    ext a
    constructor
    · rintro ⟨m, rfl⟩
      rw [Set.mem_ofPred_eq, hf_val m]
      exact dvd_mul_right p m.1
    · intro ha
      rcases ha with ⟨q, hq⟩
      have hqlt : q < p ^ (α - 1) := by
        have hlt : p * q < p * p ^ (α - 1) := by
          rw [← hq, hpow]
          exact ZMod.val_lt (Multiplicative.toAdd a)
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨⟨q, hqlt⟩, ?_⟩
      change Multiplicative.ofAdd ((p * q : ℕ) : ZMod (p ^ α)) = a
      rw [← hq, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_not_dvd_val_multiplicative_zmod_pow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    ({a : Multiplicative (ZMod (p ^ α)) | ¬ p ∣ (Multiplicative.toAdd a).val} : Set _).ncard =
      p ^ α - p ^ (α - 1) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  let S : Set (Multiplicative (ZMod (p ^ α))) :=
    {a | p ∣ (Multiplicative.toAdd a).val}
  have hcompl :
      ({a : Multiplicative (ZMod (p ^ α)) | ¬ p ∣ (Multiplicative.toAdd a).val} : Set _) = Sᶜ :=
    rfl
  rw [hcompl]
  have hsum := Set.ncard_add_ncard_compl S
  rw [natCard_multiplicative_zmod (p ^ α),
    ncard_dvd_val_multiplicative_zmod_pow hp hα] at hsum
  omega

private lemma ncard_ne_one_multiplicative_zmod {p : ℕ} (hp : p.Prime) :
    ({b : Multiplicative (ZMod p) | b ≠ 1} : Set _).ncard = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcompl : ({b : Multiplicative (ZMod p) | b ≠ 1} : Set _) = ({1} : Set _)ᶜ := by
    ext b
    simp
  rw [hcompl]
  have hsum := Set.ncard_add_ncard_compl ({1} : Set (Multiplicative (ZMod p)))
  rw [Set.ncard_singleton, natCard_multiplicative_zmod p] at hsum
  omega

private lemma prod_bound_arith {p α : ℕ} (hp : p.Prime) (hα : 2 ≤ α) :
    p ^ α + (p ^ α - p ^ (α - 1)) * (p - 1) = p ^ (α + 1) - p ^ α + p ^ (α - 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hα1 : 1 ≤ α := by omega
  have hle1 : p ^ (α - 1) ≤ p ^ α := Nat.pow_le_pow_right hp.pos (Nat.sub_le α 1)
  have hle2 : p ^ α ≤ p ^ (α + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ α)
  have hstep : p ^ α = p * p ^ (α - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hα1]
  zify [hp1, hle1, hle2]
  have hstepZ : (p : ℤ) ^ α = (p : ℤ) * (p : ℤ) ^ (α - 1) := by exact_mod_cast hstep
  rw [pow_succ, hstepZ]
  ring

/-- For every prime `p` and `α ≥ 2`, the product group `C_{p^α} × C_p` satisfies
`p^(α+1) - p^α + p^(α-1) ≤ n_{C_{p^α} × C_p}`. -/
theorem le_maxCyclicNeighborhoodSize_prod_prime_pow_prime {p α : ℕ} (hp : p.Prime)
    (hα : 2 ≤ α) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤
      maxCyclicNeighborhoodSize (Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hα1 : 1 ≤ α := by omega
  let G := Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p)
  let z : G := (Multiplicative.ofAdd ((p ^ (α - 1) : ℕ) : ZMod (p ^ α)), 1)
  have hz1 : z ≠ 1 := by
    intro h
    have h1 : ((p ^ (α - 1) : ℕ) : ZMod (p ^ α)) = 0 := by
      have hf := congrArg Prod.fst h
      exact Multiplicative.ofAdd.injective hf
    have hdvd : p ^ α ∣ p ^ (α - 1) := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hle : p ^ α ≤ p ^ (α - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have hlt : p ^ (α - 1) < p ^ α := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  let S₁ : Set G := {g : G | g.2 = 1}
  let A : Set (Multiplicative (ZMod (p ^ α))) :=
    {a | ¬ p ∣ (Multiplicative.toAdd a).val}
  let B : Set (Multiplicative (ZMod p)) := {b | b ≠ 1}
  let S₂ : Set G := A ×ˢ B
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro g hg1 hg2
    exact hg2.2 hg1
  have hS₁_sub : S₁ ⊆ cyclicNeighborhood z := by
    intro g hg
    let w : G := (Multiplicative.ofAdd (1 : ZMod (p ^ α)), 1)
    refine mem_cyclicNeighborhood_iff_exists_zpowers.mpr ⟨w, ?_, ?_⟩
    · refine Subgroup.mem_zpowers_iff.mpr ⟨((p ^ (α - 1) : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast]
      ext
      · change Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ (p ^ (α - 1)) =
          Multiplicative.ofAdd ((p ^ (α - 1) : ℕ) : ZMod (p ^ α))
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      · change (1 : Multiplicative (ZMod p)) ^ (p ^ (α - 1)) = 1
        exact one_pow _
    · refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd g.1).val : ℤ), ?_⟩
      rw [zpow_natCast]
      ext
      · change Multiplicative.ofAdd (1 : ZMod (p ^ α)) ^ (Multiplicative.toAdd g.1).val = g.1
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · change (1 : Multiplicative (ZMod p)) ^ (Multiplicative.toAdd g.1).val = g.2
        rw [one_pow]
        exact hg.symm
  have hS₂_sub : S₂ ⊆ cyclicNeighborhood z := by
    intro g hg
    rcases hg with ⟨hgA, _⟩
    let k : ZMod (p ^ α) := Multiplicative.toAdd g.1
    have hk_ne : (k.val : ZMod p) ≠ 0 := fun h0 ↦
      hgA ((ZMod.natCast_eq_zero_iff k.val p).mp h0)
    let t : ℕ := ((k.val : ZMod p)⁻¹).val
    have htk_zmod : ((t * k.val : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hk_ne]
    have htk_mod : (t * k.val) % p = 1 := by
      have hval := congrArg ZMod.val htk_zmod
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    let q : ℕ := t * k.val / p
    have htk_eq : t * k.val = p * q + 1 := by
      have hdiv : p * q + (t * k.val) % p = t * k.val := Nat.div_add_mod (t * k.val) p
      omega
    have hpow_step : p ^ (α - 1) * p = p ^ α := by
      rw [← pow_succ, Nat.sub_add_cancel hα1]
    have hgz : g ^ (t * p ^ (α - 1)) = z := by
      ext
      · change g.1 ^ (t * p ^ (α - 1)) =
          Multiplicative.ofAdd ((p ^ (α - 1) : ℕ) : ZMod (p ^ α))
        rw [← ofAdd_toAdd g.1, ← ofAdd_nsmul]
        congr 1
        change (t * p ^ (α - 1)) • k = ((p ^ (α - 1) : ℕ) : ZMod (p ^ α))
        rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val k, ← Nat.cast_mul]
        have hmul :
            t * p ^ (α - 1) * k.val = p ^ α * q + p ^ (α - 1) := by
          calc
            t * p ^ (α - 1) * k.val = p ^ (α - 1) * (t * k.val) := by ring
            _ = p ^ (α - 1) * (p * q + 1) := by rw [htk_eq]
            _ = (p ^ (α - 1) * p) * q + p ^ (α - 1) := by ring
            _ = p ^ α * q + p ^ (α - 1) := by rw [hpow_step]
        rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      · change g.2 ^ (t * p ^ (α - 1)) = 1
        have hp_dvd : p ∣ t * p ^ (α - 1) :=
          dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t
        rcases hp_dvd with ⟨r, hr⟩
        rw [hr, pow_mul, pow_eq_one_multiplicative_zmod, one_pow]
    refine mem_cyclicNeighborhood_iff_exists_zpowers.mpr ⟨g, ?_, Subgroup.mem_zpowers g⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨((t * p ^ (α - 1) : ℕ) : ℤ), by rw [zpow_natCast, hgz]⟩
  have hS₁_card : S₁.ncard = p ^ α := by
    let ι : Multiplicative (ZMod (p ^ α)) → G := fun a ↦ (a, 1)
    have hι_inj : Function.Injective ι := fun a₁ a₂ h ↦ congrArg Prod.fst h
    have hrange : Set.range ι = S₁ := by
      ext g
      constructor
      · rintro ⟨a, rfl⟩
        rfl
      · intro hg
        exact ⟨g.1, Prod.ext rfl hg.symm⟩
    rw [← hrange, Set.ncard_range_of_injective hι_inj, natCard_multiplicative_zmod (p ^ α)]
  have hS₂_card : S₂.ncard = (p ^ α - p ^ (α - 1)) * (p - 1) := by
    rw [Set.ncard_prod, ncard_not_dvd_val_multiplicative_zmod_pow hp hα1,
      ncard_ne_one_multiplicative_zmod hp]
  calc
    p ^ (α + 1) - p ^ α + p ^ (α - 1)
        = p ^ α + (p ^ α - p ^ (α - 1)) * (p - 1) := (prod_bound_arith hp hα).symm
    _ = S₁.ncard + S₂.ncard := by rw [hS₁_card, hS₂_card]
    _ = (S₁ ∪ S₂).ncard :=
      (Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂)).symm
    _ ≤ (cyclicNeighborhood z).ncard :=
      Set.ncard_le_ncard (Set.union_subset hS₁_sub hS₂_sub) (Set.toFinite _)
    _ ≤ maxCyclicNeighborhoodSize G := ncard_cyclicNeighborhood_le_max hz1

end ConcreteProductLowerBound

/-! ### Non-cyclic abelian `p`-groups and abelian characterization -/

section AbelianPGroups

private noncomputable def zmodPrimeAddHom {p m : ℕ} (hdvd : p ∣ m) :
    ZMod p →+ ZMod m :=
  ZMod.lift p ⟨zmultiplesHom (ZMod m) ((m / p : ℕ) : ZMod m), by
    change (p : ℤ) • ((m / p : ℕ) : ZMod m) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd,
      ZMod.natCast_self]⟩

private lemma zmodPrimeAddHom_injective {p m : ℕ} [NeZero p] (hm : 0 < m) (hdvd : p ∣ m) :
    Function.Injective (zmodPrimeAddHom hdvd) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hqpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) (NeZero.pos p)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcast :
      zmodPrimeAddHom hdvd x = ((x.val * (m / p) : ℕ) : ZMod m) := by
    have h1 : x = ((x.val : ℤ) : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    conv_lhs => rw [h1]
    change ZMod.lift p _ ((x.val : ℤ) : ZMod p) = _
    rw [ZMod.lift_coe]
    change (x.val : ℤ) • ((m / p : ℕ) : ZMod m) = _
    rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  rw [hcast] at hx
  have hm_dvd : m ∣ x.val * (m / p) := (ZMod.natCast_eq_zero_iff _ m).mp hx
  have hm_dvd' : p * (m / p) ∣ x.val * (m / p) := by
    rwa [Nat.mul_div_cancel' hdvd]
  have hp_dvd : p ∣ x.val := Nat.dvd_of_mul_dvd_mul_right hqpos hm_dvd'
  have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hp_dvd (ZMod.val_lt x)
  rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]

/-- Any non-cyclic finite abelian `p`-group `G` of exponent `p^α` with `α ≥ 2` satisfies
`p^(α+1) - p^α + p^(α-1) ≤ n_G`. -/
theorem le_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] {p α : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (hexp : Monoid.exponent G = p ^ α) (hα : 2 ≤ α) :
    p ^ (α + 1) - p ^ α + p ^ (α - 1) ≤ maxCyclicNeighborhoodSize G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let d := CommGroup.invariantFactors G
  obtain ⟨e⟩ := CommGroup.nonempty_mulEquiv_invariantFactors (G := G)
  have hchain : AddCommGroup.IsInvariantFactorChain d :=
    CommGroup.isInvariantFactorChain_invariantFactors (G := G)
  have hlen : 2 ≤ d.length := by
    have hnotle : ¬ d.length ≤ 1 := by
      rwa [← CommGroup.isCyclic_iff_length_invariantFactors_le_one (G := G)]
    omega
  let i₁ : Fin d.length := ⟨d.length - 2, by omega⟩
  let i₂ : Fin d.length := ⟨d.length - 1, by omega⟩
  have hi_ne : i₁ ≠ i₂ := by
    intro h
    have hval := congrArg Fin.val h
    simp [i₁, i₂] at hval
    omega
  have hne : d ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hd₂ : d[i₂] = p ^ α := by
    have hlast : d.getLast hne = d[i₂] := by
      simpa [i₂] using List.getLast_eq_getElem hne
    rw [← hlast, CommGroup.getLast_invariantFactors_eq_exponent hne, hexp]
  have hd₁_gt : 1 < d[i₁] := hchain.one_lt (List.getElem_mem _)
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hd₁_dvd_pow : d[i₁] ∣ p ^ n := by
    have hmem : d[i₁] ∣ d.prod := List.dvd_prod (List.getElem_mem _)
    rwa [CommGroup.prod_invariantFactors (G := G), hcard] at hmem
  have hp_dvd_d₁ : p ∣ d[i₁] := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hd₁_dvd_pow
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      omega
    rw [hk]
    exact dvd_pow_self p hk0
  let φ₂ : Multiplicative (ZMod (p ^ α)) →* Multiplicative (ZMod d[i₂]) :=
    (ZMod.ringEquivCongr hd₂.symm).toAddEquiv.toMultiplicative.toMonoidHom
  have hφ₂_inj : Function.Injective φ₂ :=
    (ZMod.ringEquivCongr hd₂.symm).toAddEquiv.toMultiplicative.injective
  let φ₁ : Multiplicative (ZMod p) →* Multiplicative (ZMod d[i₁]) :=
    (zmodPrimeAddHom hp_dvd_d₁).toMultiplicative
  have hφ₁_inj : Function.Injective φ₁ :=
    zmodPrimeAddHom_injective (by omega) hp_dvd_d₁
  let φ :
      Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p) →*
        ∀ i : Fin d.length, Multiplicative (ZMod d[i]) :=
    { toFun := fun x ↦ Pi.mulSingle i₂ (φ₂ x.1) * Pi.mulSingle i₁ (φ₁ x.2)
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, map_one, Pi.mulSingle_one, mul_one]
      map_mul' := fun x y ↦ by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, Pi.mulSingle_mul, Pi.mulSingle_mul]
        ac_rfl }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hφ_app (z : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p)) :
        φ z = Pi.mulSingle i₂ (φ₂ z.1) * Pi.mulSingle i₁ (φ₁ z.2) := rfl
    have h2 : φ₂ x.1 = φ₂ y.1 := by
      have hi2 := congrFun hxy i₂
      rw [hφ_app, hφ_app, Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hi_ne.symm,
        Pi.mulSingle_eq_of_ne hi_ne.symm, mul_one, mul_one] at hi2
      exact hi2
    have h1 : φ₁ x.2 = φ₁ y.2 := by
      have hi1 := congrFun hxy i₁
      rw [hφ_app, hφ_app, Pi.mul_apply, Pi.mul_apply, Pi.mulSingle_eq_of_ne hi_ne,
        Pi.mulSingle_eq_of_ne hi_ne, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
        one_mul, one_mul] at hi1
      exact hi1
    exact Prod.ext (hφ₂_inj h2) (hφ₁_inj h1)
  let ψ : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p) →* G :=
    e.symm.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := e.symm.injective.comp hφ_inj
  let K : Subgroup G := ψ.range
  let eK : Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p) ≃* K :=
    MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  have : Nontrivial (Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p)) := by
    refine ⟨⟨(1, Multiplicative.ofAdd (1 : ZMod p)), (1, 1), fun h ↦ ?_⟩⟩
    have h2 := Multiplicative.ofAdd.injective (congrArg Prod.snd h)
    exact one_ne_zero h2
  have : Nontrivial K := eK.injective.nontrivial
  calc
    p ^ (α + 1) - p ^ α + p ^ (α - 1)
        ≤ maxCyclicNeighborhoodSize
            (Multiplicative (ZMod (p ^ α)) × Multiplicative (ZMod p)) :=
          le_maxCyclicNeighborhoodSize_prod_prime_pow_prime hp hα
    _ = maxCyclicNeighborhoodSize K := maxCyclicNeighborhoodSize_congr eK
    _ ≤ maxCyclicNeighborhoodSize G := maxCyclicNeighborhoodSize_subgroup_le K

/-- Any non-cyclic finite abelian `p`-group `G` of exponent `p^α` with `α ≥ 2` satisfies
`exp(G) < n_G`. -/
theorem exponent_lt_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] {p α : ℕ} (hp : p.Prime) (hG : IsPGroup p G)
    (hnc : ¬ IsCyclic G) (hexp : Monoid.exponent G = p ^ α) (hα : 2 ≤ α) :
    Monoid.exponent G < maxCyclicNeighborhoodSize G := by
  have hle := le_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian hp hG hnc hexp hα
  have h2le : 2 * p ^ α ≤ p ^ (α + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right (p ^ α) hp.two_le
  have hpos : 0 < p ^ (α - 1) := pow_pos hp.pos (α - 1)
  omega

/-- A nontrivial finite abelian `p`-group `G` satisfies `n_G = exp(G)` if and only if `G` is
cyclic or elementary abelian. -/
theorem maxCyclicNeighborhoodSize_eq_exponent_iff_of_abelian {G : Type*} [Group G]
    [IsMulCommutative G] [Finite G] [Nontrivial G] {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    maxCyclicNeighborhoodSize G = Monoid.exponent G ↔
      IsCyclic G ∨ (⊤ : Subgroup G).IsElemAbelian p := by
  constructor
  · intro heq
    by_contra hneither
    rw [not_or] at hneither
    rcases hneither with ⟨hnc, hnea⟩
    obtain ⟨α, hexp⟩ := exists_exponent_eq_pow_of_isPGroup hp hG
    have hlt1 : 1 < Monoid.exponent G := Monoid.one_lt_exponent
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hexp
      omega
    have hα1 : α ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hexp
      apply hnea
      rw [Subgroup.isElemAbelian_iff]
      refine ⟨⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.1 b.1)⟩⟩, fun x _ ↦ ?_⟩
      rw [← hexp]
      exact Monoid.pow_exponent_eq_one x
    have hα2 : 2 ≤ α := by omega
    have hlt := exponent_lt_maxCyclicNeighborhoodSize_of_not_isCyclic_abelian hp hG hnc hexp hα2
    omega
  · rintro (hcyc | hEA)
    · exact maxCyclicNeighborhoodSize_eq_exponent_of_isCyclic
    · have hdvd : Monoid.exponent G ∣ p :=
        Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ hEA.pow_eq_one (Subgroup.mem_top x)
      have hlt1 : 1 < Monoid.exponent G := Monoid.one_lt_exponent
      have hexp : Monoid.exponent G = p :=
        (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
      rw [hexp]
      exact maxCyclicNeighborhoodSize_eq_prime_of_exponent_eq_prime hp hG hexp

end AbelianPGroups

/-! ### Sharpness identity for `C_{p^2} × C_p` -/

section SharpnessRemark

/-- For every prime `p`, the group `C_{p^2} × C_p` achieves the exact maximum cyclic neighborhood
size `p^3 - p^2 + p`. -/
theorem maxCyclicNeighborhoodSize_prod_prime_sq_prime {p : ℕ} (hp : p.Prime) :
    maxCyclicNeighborhoodSize (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)) =
      p ^ 3 - p ^ 2 + p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)
  have hlower : p ^ 3 - p ^ 2 + p ≤ maxCyclicNeighborhoodSize G := by
    simpa using le_maxCyclicNeighborhoodSize_prod_prime_pow_prime (p := p) (α := 2) hp (le_refl 2)
  have hcardG : Nat.card G = p ^ 3 := by
    rw [Nat.card_prod, natCard_multiplicative_zmod (p ^ 2), natCard_multiplicative_zmod p]
    ring
  have hP : IsPGroup p G := IsPGroup.of_card (n := 3) hcardG
  have : Nontrivial G := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [hcardG]
    calc
      1 < 2 ^ 3 := by decide
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
  obtain ⟨z, hzord, hzmax⟩ := exists_orderOf_eq_prime_ncard_cyclicNeighborhood_eq_max hp hP
  have hzpow : z ^ p = 1 := by
    have h := pow_orderOf_eq_one z
    rwa [hzord] at h
  have hupper : (cyclicNeighborhood z).ncard ≤ p ^ 3 - p ^ 2 + p := by
    by_cases hz2 : z.2 = 1
    · let T : Set G :=
        {a : Multiplicative (ZMod (p ^ 2)) | p ∣ (Multiplicative.toAdd a).val} ×ˢ
          {b : Multiplicative (ZMod p) | b ≠ 1}
      have hdisj : Disjoint (cyclicNeighborhood z) T := by
        rw [Set.disjoint_left]
        intro g hgz hgT
        rcases hgT with ⟨hg1_dvd, hg2_ne⟩
        have hg_ne : g ≠ 1 := fun h ↦ hg2_ne (congrArg Prod.snd h)
        have hzg : z ∈ Subgroup.zpowers g :=
          (mem_cyclicNeighborhood_of_orderOf_eq_prime hp hP hzord hg_ne).mp hgz
        have hgpow : g ^ p = 1 := by
          ext
          · change g.1 ^ p = 1
            rw [← ofAdd_toAdd g.1, ← ofAdd_nsmul, nsmul_eq_mul,
              ← ZMod.natCast_zmod_val (Multiplicative.toAdd g.1), ← Nat.cast_mul]
            rcases hg1_dvd with ⟨q, hq⟩
            rw [hq, show p * (p * q) = p ^ 2 * q by ring, Nat.cast_mul, ZMod.natCast_self,
              zero_mul, ofAdd_zero]
          · exact pow_eq_one_multiplicative_zmod p g.2
        have hgord : orderOf g = p := orderOf_eq_prime hgpow hg_ne
        have hgzp : g ∈ Subgroup.zpowers z :=
          mem_zpowers_of_mem_zpowers_of_orderOf_eq hzg (hzord.trans hgord.symm)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgzp
        have hg2 : g.2 = 1 := by
          have hsnd := congrArg
            (MonoidHom.snd (Multiplicative (ZMod (p ^ 2))) (Multiplicative (ZMod p))) hk
          rw [map_zpow] at hsnd
          change z.2 ^ k = g.2 at hsnd
          rw [hz2, one_zpow] at hsnd
          exact hsnd.symm
        exact hg2_ne hg2
      have hTcard : T.ncard = p * (p - 1) := by
        rw [Set.ncard_prod, ncard_dvd_val_multiplicative_zmod_pow hp (by omega),
          ncard_ne_one_multiplicative_zmod hp]
        simp
      have hsum_le : (cyclicNeighborhood z).ncard + T.ncard ≤ p ^ 3 := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hcardG,
          ← Set.ncard_univ G]
        exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      rw [hTcard] at hsum_le
      have hp2 : p ≤ p ^ 2 := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos (by omega)
      have hp23 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
      have hmul : p * (p - 1) = p ^ 2 - p := by
        rw [Nat.mul_sub_left_distrib, mul_one, sq]
      rw [hmul] at hsum_le
      omega
    · have hsub : cyclicNeighborhood z ⊆ (Subgroup.zpowers z : Set G) := by
        intro g hgz
        by_cases hg1 : g = 1
        · rw [hg1]
          exact one_mem _
        · have hzg : z ∈ Subgroup.zpowers g :=
            (mem_cyclicNeighborhood_of_orderOf_eq_prime hp hP hzord hg1).mp hgz
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzg
          have hndvd : ¬ ((p : ℤ) ∣ k) := by
            rintro ⟨m, rfl⟩
            have h2 : z.2 = 1 := by
              have hsnd := congrArg
                (MonoidHom.snd (Multiplicative (ZMod (p ^ 2))) (Multiplicative (ZMod p))) hk
              rw [map_zpow] at hsnd
              change g.2 ^ ((p : ℤ) * m) = z.2 at hsnd
              rw [zpow_mul, zpow_natCast, pow_eq_one_multiplicative_zmod p g.2, one_zpow] at hsnd
              exact hsnd.symm
            exact hz2 h2
          have hcop : IsCoprime k (p : ℤ) :=
            ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd).symm
          obtain ⟨u, v, huv⟩ := hcop
          have hg_p2 : g ^ (p ^ 2) = 1 := by
            ext
            · exact pow_eq_one_multiplicative_zmod (p ^ 2) g.1
            · let y : Multiplicative (ZMod p) := g.2
              change y ^ (p ^ 2) = 1
              rw [sq, pow_mul, pow_eq_one_multiplicative_zmod p y, one_pow]
          have hg_p : g ^ (p : ℤ) = 1 := by
            have hexp_eq :
                (p : ℤ) = k * ((p : ℤ) * u) + ((p ^ 2 : ℕ) : ℤ) * v := by
              have h := congrArg ((p : ℤ) * ·) huv
              push_cast
              linarith
            have hterm1 : (g ^ k) ^ ((p : ℤ) * u) = 1 := by
              rw [hk, zpow_mul, zpow_natCast, hzpow, one_zpow]
            have hterm2 : (g ^ ((p ^ 2 : ℕ) : ℤ)) ^ v = 1 := by
              rw [zpow_natCast, hg_p2, one_zpow]
            calc
              g ^ (p : ℤ)
                  = g ^ (k * ((p : ℤ) * u) + ((p ^ 2 : ℕ) : ℤ) * v) := by rw [← hexp_eq]
              _ = g ^ (k * ((p : ℤ) * u)) * g ^ (((p ^ 2 : ℕ) : ℤ) * v) := zpow_add g _ _
              _ = (g ^ k) ^ ((p : ℤ) * u) * (g ^ ((p ^ 2 : ℕ) : ℤ)) ^ v := by
                    rw [zpow_mul g k, zpow_mul g ((p ^ 2 : ℕ) : ℤ)]
              _ = 1 := by rw [hterm1, hterm2, mul_one]
          refine Subgroup.mem_zpowers_iff.mpr ⟨u, ?_⟩
          calc
            z ^ u = (g ^ k) ^ u := by rw [hk]
            _ = g ^ (k * u) := by rw [← zpow_mul]
            _ = g ^ (k * u) * (g ^ (p : ℤ)) ^ v := by rw [hg_p, one_zpow, mul_one]
            _ = g ^ (u * k + v * (p : ℤ)) := by
                  rw [← zpow_mul, ← zpow_add]
                  congr 1
                  ring
            _ = g := by rw [huv, zpow_one]
      have hle_p : (cyclicNeighborhood z).ncard ≤ p := by
        calc
          (cyclicNeighborhood z).ncard ≤ (Subgroup.zpowers z : Set G).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = Nat.card (Subgroup.zpowers z) := (Nat.card_coe_set_eq _).symm
          _ = orderOf z := Nat.card_zpowers z
          _ = p := hzord
      exact hle_p.trans (Nat.le_add_left p (p ^ 3 - p ^ 2))
  exact le_antisymm (hzmax ▸ hupper) hlower

end SharpnessRemark

end

end Papers.arxiv_2408_16545
