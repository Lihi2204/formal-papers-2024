module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Papers.arxiv_2407_13600.FiniteAndCyclic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Abelian Groups, Torsion-Free Total Orderability, and $3$-Spherical Orderability

This module formalizes all abelian-group theorems of `arXiv:2407.13600`:
- **Ultrafilter Compactness for Spherical Orderability**: `n ∈ sphericalSpectrum G` (`2 ≤ n`) holds
  if and only if `n ∈ sphericalSpectrum H` for every finitely generated subgroup `H ≤ G`.
- **Total Spherical Orderability of $\mathbb{Z}$ and Torsion-Free Abelian Groups**
  (`Proposition \label{pr_so1_tot}` and `Theorem \label{th_tf_tot}`): Levi's bi-orderability
  theorem for torsion-free abelian groups (proved under standard Lean axioms via compactness and
  the structure theorem for finitely generated abelian groups) and total spherical orderability.
- **Sharp Repaired `Corollary \label{cor_circ_cr2}`** (`3 ∈ sphericalSpectrum G` for Abelian
  Groups): an abelian group `G` is $3$-spherically orderable if and only if `G` contains **at most
  one element of order $2$** (`∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b`).

## Main declarations

- `Papers.arxiv_2407_13600.mem_sphericalSpectrum_of_fg_subgroups`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_iff_forall_fg_subgroup`.
- `Papers.arxiv_2407_13600.isAddTotallySphericallyOrderable_int`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_int`,
  `Papers.arxiv_2407_13600.isBiOrderable_of_commGroup_isMulTorsionFree`,
  `Papers.arxiv_2407_13600.isTotallySphericallyOrderable_of_commGroup_isMulTorsionFree`,
  `Papers.arxiv_2407_13600.isAddTotallySphericallyOrderable_of_addCommGroup_isAddTorsionFree`.
- `Papers.arxiv_2407_13600.mem_addSphericalSpectrum_three_prod_zmod_odd`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_three_commGroup_iff`,
  `Papers.arxiv_2407_13600.mem_addSphericalSpectrum_three_addCommGroup_iff`,
  `Papers.arxiv_2407_13600.mem_sphericalSpectrum_three_of_commGroup_no_two_torsion`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 316–325 and 491–516).

## Formalization notes

See `Papers/arxiv_2407_13600/README.md` (`## Formalization Notes`) for the counterexample and
complete characterization repairing `Corollary \label{cor_circ_cr2}` (`main.tex:322–324`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-! ### Section 1: Ultrafilter compactness for spherical orderability -/

/-- **Ultrafilter Compactness for Spherical Orderability**:
if `2 ≤ n` and every finitely generated subgroup `H ≤ G` is $n$-spherically orderable, then `G`
itself is $n$-spherically orderable. -/
theorem mem_sphericalSpectrum_of_fg_subgroups {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (hfg : ∀ H : Subgroup G, H.FG → n ∈ sphericalSpectrum H) :
    n ∈ sphericalSpectrum G := by
  classical
  let U : Ultrafilter (Finset G) := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter (Finset G)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  let H_of : Finset G → Subgroup G := fun S ↦ Subgroup.closure (S : Set G)
  have hH_fg : ∀ S : Finset G, (H_of S).FG := fun S ↦ Subgroup.isMulFG_iff.mpr ⟨S, rfl⟩
  let K_S : ∀ S : Finset G, (Fin n → H_of S) → Prop := fun S ↦
    Classical.choose ((isNSphericallyOrderable_iff.mp (hfg (H_of S) (hH_fg S))).2)
  have hK_S : ∀ S : Finset G, IsBiInvariantSphericalOrder hn (K_S S) := fun S ↦
    Classical.choose_spec ((isNSphericallyOrderable_iff.mp (hfg (H_of S) (hH_fg S))).2)
  have hmem_single : ∀ g : G, {S : Finset G | g ∈ H_of S} ∈ U := fun g ↦ by
    refine hU_le (Filter.mem_atTop_sets.mpr ⟨{g}, fun S hS ↦ ?_⟩)
    exact Subgroup.subset_closure (Finset.singleton_subset_iff.mp hS)
  have hmem_tuple : ∀ x : Fin n → G, {S : Finset G | ∀ i : Fin n, x i ∈ H_of S} ∈ U := fun x ↦ by
    let T : Finset G := Finset.univ.image x
    refine hU_le (Filter.mem_atTop_sets.mpr ⟨T, fun S hS i ↦ ?_⟩)
    exact Subgroup.subset_closure (hS (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  let K : (Fin n → G) → Prop := fun x ↦
    {S : Finset G | ∃ hx : ∀ i : Fin n, x i ∈ H_of S, K_S S (fun i ↦ ⟨x i, hx i⟩)} ∈ U
  have hord : IsSphericalOrder hn K :=
    { perm_even := fun σ hσ x hx ↦ by
        refine Filter.mem_of_superset hx fun S ⟨hs, hKS⟩ ↦ ?_
        refine ⟨fun i ↦ hs (σ i), ?_⟩
        exact (hK_S S).isSphericalOrder.perm_even σ hσ (fun i ↦ ⟨x i, hs i⟩) hKS
      swap_iff_not_injective := fun {i j} hij x ↦ by
        constructor
        · rintro ⟨h1, h2⟩ hinj
          have hinter : ({S : Finset G | ∃ hx : ∀ k, x k ∈ H_of S, K_S S (fun k ↦ ⟨x k, hx k⟩)} ∩
              {S : Finset G | ∃ hx' : ∀ k, x (Equiv.swap i j k) ∈ H_of S,
                K_S S (fun k ↦ ⟨x (Equiv.swap i j k), hx' k⟩)}) ∈ (U : Filter (Finset G)) :=
            Filter.inter_mem h1 h2
          obtain ⟨S, ⟨hs1, hK1⟩, ⟨hs2, hK2⟩⟩ := Filter.nonempty_of_mem hinter
          have hswap_eq : (fun k ↦ (⟨x (Equiv.swap i j k), hs2 k⟩ : H_of S)) =
              (fun k ↦ ⟨x k, hs1 k⟩) ∘ Equiv.swap i j := rfl
          rw [hswap_eq] at hK2
          have hninj_S := ((hK_S S).isSphericalOrder.swap_iff_not_injective hij _).mp ⟨hK1, hK2⟩
          exact hninj_S fun a b hab ↦ hinj (congrArg Subtype.val hab)
        · intro hninj
          obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : Fin n, x a = x b ∧ a ≠ b := by
            by_contra hall; push Not at hall; exact hninj fun a b h ↦ hall a b h
          refine ⟨Filter.mem_of_superset (hmem_tuple x) fun S hs ↦ ?_,
            Filter.mem_of_superset (hmem_tuple (x ∘ Equiv.swap i j)) fun S hs ↦ ?_⟩
          · refine ⟨hs, (((hK_S S).isSphericalOrder.swap_iff_not_injective hij _).mpr ?_).1⟩
            exact fun hinj_S ↦ hab_ne (hinj_S (Subtype.ext hab_eq))
          · refine ⟨hs, (((hK_S S).isSphericalOrder.swap_iff_not_injective hij _).mpr ?_).1⟩
            intro hinj_S
            have h1 : (Equiv.swap i j).symm a ≠ (Equiv.swap i j).symm b :=
              (Equiv.swap i j).symm.injective.ne hab_ne
            refine h1 (hinj_S (Subtype.ext ?_))
            simp [Function.comp_apply, hab_eq]
      exists_update := fun x hx t ↦ by
        have hbase : ({S : Finset G | ∃ hs : ∀ k, x k ∈ H_of S, K_S S (fun k ↦ ⟨x k, hs k⟩)} ∩
            {S : Finset G | t ∈ H_of S}) ∈ U := Filter.inter_mem hx (hmem_single t)
        let B : Fin n → Set (Finset G) := fun idx ↦
          {S : Finset G | ∃ hu : ∀ k, Function.update x idx t k ∈ H_of S,
            K_S S (fun k ↦ ⟨Function.update x idx t k, hu k⟩)}
        have hcov : (⋃ idx ∈ (Set.univ : Set (Fin n)), B idx) ∈ U := by
          refine Filter.mem_of_superset hbase ?_
          rintro S ⟨⟨hs, hKS⟩, ht⟩
          obtain ⟨idx, hupd_S⟩ :=
            (hK_S S).isSphericalOrder.exists_update (fun k ↦ ⟨x k, hs k⟩) hKS ⟨t, ht⟩
          refine Set.mem_iUnion₂.mpr ⟨idx, Set.mem_univ idx, ?_⟩
          have hu : ∀ k : Fin n, Function.update x idx t k ∈ H_of S := fun k ↦ by
            by_cases hk : k = idx
            · subst hk; simpa using ht
            · rw [Function.update_of_ne hk]; exact hs k
          refine ⟨hu, ?_⟩
          have heq : (fun k ↦ (⟨Function.update x idx t k, hu k⟩ : H_of S)) =
              Function.update (fun k ↦ (⟨x k, hs k⟩ : H_of S)) idx ⟨t, ht⟩ := by
            ext k
            by_cases hk : k = idx
            · subst hk; simp
            · simp [Function.update_of_ne hk]
          rwa [heq]
        obtain ⟨idx, _, hidx⟩ := (U.finite_biUnion_mem_iff Set.finite_univ).mp hcov
        exact ⟨idx, hidx⟩
      mem_or_swap := fun {i j} hij x ↦ by
        let A₁ : Set (Finset G) :=
          {S : Finset G | ∃ hs : ∀ k, x k ∈ H_of S, K_S S (fun k ↦ ⟨x k, hs k⟩)}
        let A₂ : Set (Finset G) :=
          {S : Finset G | ∃ hs : ∀ k, (x ∘ Equiv.swap i j) k ∈ H_of S,
            K_S S (fun k ↦ ⟨(x ∘ Equiv.swap i j) k, hs k⟩)}
        have hunion : A₁ ∪ A₂ ∈ U := by
          refine Filter.mem_of_superset (hmem_tuple x) fun S hs ↦ ?_
          rcases (hK_S S).isSphericalOrder.mem_or_swap hij (fun k ↦ ⟨x k, hs k⟩) with h1 | h2
          · exact Or.inl ⟨hs, h1⟩
          · exact Or.inr ⟨fun k ↦ hs (Equiv.swap i j k), h2⟩
        exact Ultrafilter.union_mem_iff.mp hunion }
  refine ⟨hn, K, ⟨hord, fun x y hx ↦ ?_, fun x y hx ↦ ?_⟩⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hx (hmem_single y)) ?_
    rintro S ⟨⟨hs, hKS⟩, hy⟩
    exact ⟨fun i ↦ (H_of S).mul_mem (hs i) hy,
      (hK_S S).mul_right (fun i ↦ ⟨x i, hs i⟩) ⟨y, hy⟩ hKS⟩
  · refine Filter.mem_of_superset (Filter.inter_mem hx (hmem_single y)) ?_
    rintro S ⟨⟨hs, hKS⟩, hy⟩
    exact ⟨fun i ↦ (H_of S).mul_mem hy (hs i),
      (hK_S S).mul_left (fun i ↦ ⟨x i, hs i⟩) ⟨y, hy⟩ hKS⟩

/-- **Local-to-Global Equivalence for Spherical Orderability**:
for any group `G` and any `n : ℕ`, `n ∈ sphericalSpectrum G` if and only if
`n ∈ sphericalSpectrum H` for every finitely generated subgroup `H ≤ G`. -/
theorem mem_sphericalSpectrum_iff_forall_fg_subgroup {G : Type*} [Group G] (n : ℕ) :
    n ∈ sphericalSpectrum G ↔ ∀ H : Subgroup G, H.FG → n ∈ sphericalSpectrum H := by
  refine ⟨fun hn H _ ↦ sphericalSpectrum_subgroup H hn, fun hfg ↦ ?_⟩
  have hbot : n ∈ sphericalSpectrum (⊥ : Subgroup G) :=
    hfg ⊥ (Subgroup.isMulFG_iff.mpr ⟨∅, by simp⟩)
  exact mem_sphericalSpectrum_of_fg_subgroups (two_le_of_mem_sphericalSpectrum hbot) hfg

/-! ### Section 2: $\mathbb{Z}$ and torsion-free abelian groups
(`Proposition \label{pr_so1_tot}` and `Theorem \label{th_tf_tot}`) -/

/-- **`Proposition \label{pr_so1_tot}` (`main.tex:491–493`, multiplicative form)**:
`Multiplicative ℤ` is totally spherically orderable. -/
theorem isTotallySphericallyOrderable_multiplicative_int :
    IsTotallySphericallyOrderable (Multiplicative ℤ) :=
  isTotallySphericallyOrderable_of_isBiOrderable Group.isBiOrderable_multiplicative_int

/-- **`Proposition \label{pr_so1_tot}` (`main.tex:491–493`, additive form)**:
the group $\mathbb{Z}$ is totally spherically orderable. -/
theorem isAddTotallySphericallyOrderable_int : IsAddTotallySphericallyOrderable ℤ := by
  rw [isAddTotallySphericallyOrderable_iff, addSphericalSpectrum_eq]
  exact isTotallySphericallyOrderable_multiplicative_int

/-- **`Proposition \label{pr_so1_tot}` (`main.tex:503–505`, spectrum formula)**:
`addSphericalSpectrum ℤ = {n : ℕ | 2 ≤ n}`. -/
theorem addSphericalSpectrum_int : addSphericalSpectrum ℤ = {n : ℕ | 2 ≤ n} :=
  isAddTotallySphericallyOrderable_int

private lemma isBiOrderable_pi_fin (Γ : Type*) [Group Γ] (hΓ : Group.IsBiOrderable Γ) :
    ∀ n : ℕ, Group.IsBiOrderable (Fin n → Γ)
  | 0 => by
      have _ : Subsingleton (Fin 0 → Γ) := ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
      have h2 : 2 ∈ sphericalSpectrum (Fin 0 → Γ) :=
        (isTotallySphericallyOrderable_of_subsingleton _).symm.subset (by omega : 2 ≤ 2)
      exact (mem_sphericalSpectrum_two_iff_isBiOrderable _).mp h2
  | n + 1 => by
      let e : (Fin (n + 1) → Γ) ≃* Γ × (Fin n → Γ) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ Fin.cons_self_tail f
          right_inv := fun p ↦ by
            refine Prod.ext ?_ (funext fun i ↦ ?_) <;> simp
          map_mul' := fun _ _ ↦ rfl }
      exact e.isBiOrderable_iff.mpr (hΓ.prod (isBiOrderable_pi_fin Γ hΓ n))

/-- A finite power of a bi-orderable group is bi-orderable. -/
theorem isBiOrderable_pi_finite {ι Γ : Type*} [Finite ι] [Group Γ]
    (hΓ : Group.IsBiOrderable Γ) : Group.IsBiOrderable (ι → Γ) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let m : (ι → Γ) ≃* (Fin (Fintype.card ι) → Γ) :=
    { toFun := fun f k ↦ f (e.symm k)
      invFun := fun g i ↦ g (e i)
      left_inv := fun f ↦ funext fun i ↦ congrArg f (e.symm_apply_apply i)
      right_inv := fun g ↦ funext fun k ↦ congrArg g (e.apply_symm_apply k)
      map_mul' := fun _ _ ↦ rfl }
  exact m.isBiOrderable_iff.mpr (isBiOrderable_pi_fin Γ hΓ (Fintype.card ι))

/-- **Levi's Theorem (`main.tex:508–510`)**:
every torsion-free abelian group is bi-orderable. -/
theorem isBiOrderable_of_commGroup_isMulTorsionFree (G : Type*) [CommGroup G]
    [IsMulTorsionFree G] : Group.IsBiOrderable G := by
  rw [← mem_sphericalSpectrum_two_iff_isBiOrderable]
  refine mem_sphericalSpectrum_of_fg_subgroups le_rfl fun H hH_fg ↦ ?_
  have _ : Group.FG H := hH_fg
  have _ : IsMulTorsionFree H :=
    ⟨fun {n} hn a b hab hpow ↦ Subtype.ext <|
      eq_of_pow_eq_pow_of_commute hn (Commute.all a.1 b.1) (congrArg Subtype.val hpow)⟩
  obtain ⟨ι, j, _, _, p, hp, e, ⟨iso⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  have he0 : ∀ i : ι, e i = 0 := by
    intro i
    by_contra hne
    have hgt1 : 1 < p i ^ e i := one_lt_pow₀ (hp i).one_lt hne
    have _ : NeZero (p i ^ e i) := ⟨by omega⟩
    have _ : Fact (1 < p i ^ e i) := ⟨hgt1⟩
    classical
    let z : (k : ι) → Multiplicative (ZMod (p k ^ e k)) :=
      Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p i ^ e i)))
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have h10 : (1 : ZMod (p i ^ e i)) = 0 :=
        Multiplicative.ofAdd.injective (by simpa [z] using congrFun hz1 i)
      exact one_ne_zero h10
    have hz_pow : z ^ (p i ^ e i) = 1 := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [z, Pi.pow_apply, Pi.mulSingle_eq_same, Pi.one_apply, ← ofAdd_nsmul,
          nsmul_one, ZMod.natCast_self, ofAdd_zero]
      · simp [z, hki]
    let h_el : H := iso.symm (1, z)
    have hh_ne1 : h_el ≠ 1 := by
      intro hh1
      have := iso.symm.injective (hh1.trans (map_one iso.symm).symm)
      exact hz_ne1 (Prod.mk.inj this).2
    have hh_pow : h_el ^ (p i ^ e i) = (1 : H) ^ (p i ^ e i) := by
      rw [one_pow, ← map_pow, Prod.pow_def, one_pow, hz_pow, Prod.mk_one_one, map_one]
    exact hh_ne1 (eq_of_pow_eq_pow_of_commute (by omega) (Commute.one_right h_el) hh_pow)
  have _ : Subsingleton ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    ⟨fun f g ↦ funext fun i ↦ by
      have : Subsingleton (ZMod (p i ^ e i)) := ZMod.subsingleton_iff.mpr (by simp [he0 i])
      exact Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
  have hfree_bi : Group.IsBiOrderable (j → Multiplicative ℤ) :=
    isBiOrderable_pi_finite Group.isBiOrderable_multiplicative_int
  have htriv_bi : Group.IsBiOrderable ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
    (mem_sphericalSpectrum_two_iff_isBiOrderable _).mp
      ((isTotallySphericallyOrderable_of_subsingleton _).symm.subset (by omega : 2 ≤ 2))
  have hH_bi : Group.IsBiOrderable H :=
    iso.isBiOrderable_iff.mpr (hfree_bi.prod htriv_bi)
  exact (mem_sphericalSpectrum_two_iff_isBiOrderable H).mpr hH_bi

/-- **`Theorem \label{th_tf_tot}` (`main.tex:513–515`, multiplicative form)**:
every torsion-free abelian group is totally spherically orderable. -/
theorem isTotallySphericallyOrderable_of_commGroup_isMulTorsionFree (G : Type*) [CommGroup G]
    [IsMulTorsionFree G] : IsTotallySphericallyOrderable G :=
  isTotallySphericallyOrderable_of_isBiOrderable
    (isBiOrderable_of_commGroup_isMulTorsionFree G)

/-- **`Theorem \label{th_tf_tot}` (`main.tex:513–515`, additive form)**:
every torsion-free additive abelian group is totally spherically orderable. -/
theorem isAddTotallySphericallyOrderable_of_addCommGroup_isAddTorsionFree (G : Type*)
    [AddCommGroup G] [IsAddTorsionFree G] : IsAddTotallySphericallyOrderable G := by
  rw [isAddTotallySphericallyOrderable_iff, addSphericalSpectrum_eq,
    ← isTotallySphericallyOrderable_iff]
  exact isTotallySphericallyOrderable_of_commGroup_isMulTorsionFree (Multiplicative G)

/-! ### Section 3: Sharp repaired `Corollary \label{cor_circ_cr2}` — characterization of
$3$-spherically orderable abelian groups -/

/-- **Klein-Four Obstruction (`⇒` of Repaired `Corollary \label{cor_circ_cr2}`)**:
if an abelian group `G` is $3$-spherically orderable, then `G` has at most one element of order $2$
(`∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b`). -/
theorem eq_one_or_eq_of_sq_eq_one_of_mem_sphericalSpectrum_three {G : Type*} [CommGroup G]
    (h3 : 3 ∈ sphericalSpectrum G) {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    a = 1 ∨ b = 1 ∨ a = b := by
  by_contra hcontr
  push Not at hcontr
  rcases hcontr with ⟨ha1, hb1, hab⟩
  obtain ⟨_, K0, hK0⟩ := h3
  have ha_mul : a * a = 1 := by simpa [sq] using ha
  have hb_mul : b * b = 1 := by simpa [sq] using hb
  let c : G := a * b
  have hc1 : c ≠ 1 := fun hc ↦ hab <| by
    dsimp only [c] at hc
    calc a = a * (b * b) := by rw [hb_mul, mul_one]
      _ = (a * b) * b := by rw [mul_assoc]
      _ = b := by rw [hc, one_mul]
  have hca : c ≠ a := fun hc ↦ hb1 <| mul_left_cancel (hc.trans (mul_one a).symm)
  have hcb : c ≠ b := fun hc ↦ ha1 <| mul_right_cancel (b := b) (hc.trans (one_mul b).symm)
  have hac : a * c = b := by dsimp [c]; rw [← mul_assoc, ha_mul, one_mul]
  have hbc : b * c = a := by dsimp [c]; rw [mul_comm b (a * b), mul_assoc, hb_mul, mul_one]
  have hba : b * a = c := mul_comm b a
  let x₀ : Fin 3 → G := ![1, a, b]
  obtain ⟨K, hK, hKx₀⟩ :
      ∃ K : (Fin 3 → G) → Prop, IsBiInvariantSphericalOrder (by omega) K ∧ K x₀ := by
    by_cases h : K0 x₀
    · exact ⟨K0, hK0, h⟩
    · exact ⟨dualSphericalOrder K0, hK0.dual, Or.inl h⟩
  have hinj3 : ∀ u v w : G, u ≠ v → v ≠ w → u ≠ w → Function.Injective ![u, v, w] := by
    intro u v w huv hvw huw i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hnot_swap : ∀ (y : Fin 3 → G) {i j : Fin 3}, i < j →
      Function.Injective y → K y → ¬ K (y ∘ Equiv.swap i j) := by
    intro y i j hij hinj hKy hKsw
    exact ((hK.isSphericalOrder.swap_iff_not_injective hij y).mp ⟨hKy, hKsw⟩) hinj
  have hKy_c : K ![c, b, a] := by
    have htr := hK.mul_right x₀ c hKx₀
    have heq : (fun i ↦ x₀ i * c) = ![c, b, a] := by
      ext i; fin_cases i <;> simp [x₀, hac, hbc]
    rwa [heq] at htr
  have hKy_b : K ![b, c, 1] := by
    have htr := hK.mul_right x₀ b hKx₀
    have heq : (fun i ↦ x₀ i * b) = ![b, c, 1] := by
      ext i; fin_cases i <;> simp [x₀, c, hb_mul]
    rwa [heq] at htr
  have hKy_a : K ![a, 1, c] := by
    have htr := hK.mul_right x₀ a hKx₀
    have heq : (fun i ↦ x₀ i * a) = ![a, 1, c] := by
      ext i; fin_cases i <;> simp [x₀, ha_mul, hba]
    rwa [heq] at htr
  obtain ⟨idx, hupd⟩ := hK.isSphericalOrder.exists_update x₀ hKx₀ c
  have hidx_cases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by fin_cases idx <;> decide
  rcases hidx_cases with rfl | rfl | rfl
  · have heq : Function.update x₀ 0 c = ![c, b, a] ∘ Equiv.swap (1 : Fin 3) 2 := by
      ext k; fin_cases k <;> rfl
    rw [heq] at hupd
    exact hnot_swap ![c, b, a] (by decide) (hinj3 c b a hcb hab.symm hca) hKy_c hupd
  · have heq : Function.update x₀ 1 c = ![b, c, 1] ∘ Equiv.swap (0 : Fin 3) 2 := by
      ext k; fin_cases k <;> rfl
    rw [heq] at hupd
    exact hnot_swap ![b, c, 1] (by decide) (hinj3 b c 1 hcb.symm hc1 hb1) hKy_b hupd
  · have heq : Function.update x₀ 2 c = ![a, 1, c] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext k; fin_cases k <;> rfl
    rw [heq] at hupd
    exact hnot_swap ![a, 1, c] (by decide) (hinj3 a 1 c ha1 hc1.symm hca.symm) hKy_a hupd

private def zmodHalfPos {m : ℕ} (d : ZMod m) : Prop :=
  d ≠ 0 ∧ 2 * d.val < m

private def zmodCircSum {m : ℕ} (z : Fin 3 → ZMod m) : ℕ :=
  (z 1 - z 0).val + (z 2 - z 1).val + (z 0 - z 2).val

private lemma zmod_val_add_neg_of_ne_zero {m : ℕ} [NeZero m] {d : ZMod m} (hd : d ≠ 0) :
    d.val + (-d).val = m := by
  have _ : NeZero d := ⟨hd⟩
  have hlt : d.val < m := d.val_lt
  rw [ZMod.val_neg_of_ne_zero d]
  omega

private lemma zmodHalfPos_neg_iff {m : ℕ} [NeZero m] (hodd : Odd m) {d : ZMod m} (hd : d ≠ 0) :
    zmodHalfPos (-d) ↔ ¬ zmodHalfPos d := by
  have hsum := zmod_val_add_neg_of_ne_zero hd
  have hneg_ne : -d ≠ 0 := neg_ne_zero.mpr hd
  obtain ⟨k, rfl⟩ := hodd
  unfold zmodHalfPos
  exact ⟨fun ⟨_, hlt⟩ ⟨_, hlt'⟩ ↦ by omega, fun hnot ↦ ⟨hneg_ne, by
    have : ¬ (2 * d.val < 2 * k + 1) := fun hlt ↦ hnot ⟨hd, hlt⟩
    omega⟩⟩

private lemma zmodCircSum_eq_m_or_two_m {m : ℕ} [NeZero m] (_hm3 : 3 ≤ m) {z : Fin 3 → ZMod m}
    (hinj : Function.Injective z) :
    zmodCircSum z = m ∨ zmodCircSum z = 2 * m := by
  have hd01 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hd12 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hd20 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hpos : ∀ d : ZMod m, d ≠ 0 → 1 ≤ d.val := fun d hd ↦
    Nat.pos_of_ne_zero fun h0 ↦ hd (ZMod.val_injective m (by simpa using h0))
  have h1 := hpos _ hd01; have h1_lt := (z 1 - z 0).val_lt
  have h2 := hpos _ hd12; have h2_lt := (z 2 - z 1).val_lt
  have h3 := hpos _ hd20; have h3_lt := (z 0 - z 2).val_lt
  have hcast : ((zmodCircSum z : ℕ) : ZMod m) = 0 := by
    dsimp only [zmodCircSum]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    abel
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (zmodCircSum z) m).mp hcast
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    dsimp only [zmodCircSum] at hk
    omega
  have hk_lt3 : k < 3 := by
    by_contra hge3
    have hmul : m * 3 ≤ m * k := Nat.mul_le_mul_left m (by omega)
    dsimp only [zmodCircSum] at hk
    omega
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · exact Or.inl (by simpa using hk)
  · exact Or.inr (by linarith)

/-- Lexicographic 3-case $3$-spherical order on `A × ZMod m` (`Odd m`, `3 ≤ m`) splicing a
bi-invariant $3$-spherical order `KA` on `A` with the cyclic tournament and circular order on
`ZMod m`. -/
private def splicedSpherical3 {A : Type*} {m : ℕ}
    (KA : (Fin 3 → A) → Prop) (x : Fin 3 → A × ZMod m) : Prop :=
  ¬ Function.Injective x ∨
    (((x 0).1 ≠ (x 1).1 ∧ (x 1).1 ≠ (x 2).1 ∧ (x 2).1 ≠ (x 0).1) ∧ KA (fun i ↦ (x i).1)) ∨
    ((x 0).1 = (x 1).1 ∧ (x 1).1 ≠ (x 2).1 ∧ zmodHalfPos ((x 1).2 - (x 0).2)) ∨
    ((x 1).1 = (x 2).1 ∧ (x 2).1 ≠ (x 0).1 ∧ zmodHalfPos ((x 2).2 - (x 1).2)) ∨
    ((x 2).1 = (x 0).1 ∧ (x 0).1 ≠ (x 1).1 ∧ zmodHalfPos ((x 0).2 - (x 2).2)) ∨
    ((x 0).1 = (x 1).1 ∧ (x 1).1 = (x 2).1 ∧ zmodCircSum (fun i ↦ (x i).2) = m)

private lemma perm_fin3_eq_of_sign_one :
    ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 →
      σ = 1 ∨ σ = finRotate 3 ∨ σ = finRotate 3 * finRotate 3 := by decide

private lemma splicedSpherical3_finRotate {A : Type*} {m : ℕ}
    {KA : (Fin 3 → A) → Prop} (hKA : IsSphericalOrder (by omega) KA)
    (x : Fin 3 → A × ZMod m) (hx : splicedSpherical3 KA x) :
    splicedSpherical3 KA (x ∘ finRotate 3) := by
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  rcases hx with hninj | h1 | h2 | h3 | h4 | h5
  · exact Or.inl fun hinj ↦ hninj (hinj.of_comp_right (finRotate 3).surjective)
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · simp only [Function.comp_apply, hr0, hr1, hr2]
      exact ⟨h1.1.2.1, h1.1.2.2, h1.1.1⟩
    · exact hKA.perm_finRotate_of_odd (by decide) (fun i ↦ (x i).1) h1.2
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp only [Function.comp_apply, hr0, hr1, hr2]
    exact ⟨h2.1, h2.2.1, h2.2.2⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    simp only [Function.comp_apply, hr0, hr1, hr2]
    exact ⟨h3.1, h3.2.1, h3.2.2⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    simp only [Function.comp_apply, hr0, hr1, hr2]
    exact ⟨h4.1, h4.2.1, h4.2.2⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    simp only [Function.comp_apply, hr0, hr1, hr2, zmodCircSum] at h5 ⊢
    exact ⟨h5.2.1, h5.2.1.symm.trans h5.1.symm, by omega⟩

private lemma splicedSpherical3_perm_even {A : Type*} {m : ℕ}
    {KA : (Fin 3 → A) → Prop} (hKA : IsSphericalOrder (by omega) KA)
    (σ : Equiv.Perm (Fin 3)) (hσ : Equiv.Perm.sign σ = 1)
    (x : Fin 3 → A × ZMod m) (hx : splicedSpherical3 KA x) :
    splicedSpherical3 KA (x ∘ σ) := by
  rcases perm_fin3_eq_of_sign_one σ hσ with rfl | rfl | rfl
  · exact hx
  · exact splicedSpherical3_finRotate hKA x hx
  · have heq : x ∘ ⇑(finRotate 3 * finRotate 3) = (x ∘ finRotate 3) ∘ finRotate 3 := rfl
    rw [heq]
    exact splicedSpherical3_finRotate hKA _ (splicedSpherical3_finRotate hKA x hx)

private lemma splicedSpherical3_swap01_iff_of_injective {A : Type*} {m : ℕ}
    [NeZero m] (hm3 : 3 ≤ m) (hodd : Odd m) {KA : (Fin 3 → A) → Prop}
    (hKA : IsSphericalOrder (by omega) KA) {x : Fin 3 → A × ZMod m}
    (hinj : Function.Injective x) :
    splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔ ¬ splicedSpherical3 KA x := by
  have hs0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have hs1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have hs2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have hinj_sw : Function.Injective (x ∘ Equiv.swap 0 1) :=
    hinj.comp (Equiv.swap 0 1).injective
  by_cases ha01 : (x 0).1 = (x 1).1
  · by_cases ha12 : (x 1).1 = (x 2).1
    · have hz_inj : Function.Injective (fun i ↦ (x i).2) := fun i j hij ↦ hinj <| Prod.ext (by
        fin_cases i <;> fin_cases j <;> simp_all) hij
      have ha10 : (x 1).1 = (x 0).1 := ha01.symm
      have ha02 : (x 0).1 = (x 2).1 := ha01.trans ha12
      have hlhs : splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔
          zmodCircSum ((fun i ↦ (x i).2) ∘ Equiv.swap 0 1) = m := by
        unfold splicedSpherical3
        simp only [hinj_sw, not_true_eq_false, Function.comp_apply, hs0, hs1, hs2, false_or]
        exact ⟨fun h ↦ by rcases h with h | h | h | h | h <;> first | exact h.2.2 | exfalso; tauto,
          fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨ha10, ha02, h⟩)))⟩
      have hrhs : splicedSpherical3 KA x ↔ zmodCircSum (fun i ↦ (x i).2) = m := by
        unfold splicedSpherical3
        simp only [hinj, not_true_eq_false, false_or]
        exact ⟨fun h ↦ by rcases h with h | h | h | h | h <;> first | exact h.2.2 | exfalso; tauto,
          fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨ha01, ha12, h⟩)))⟩
      rw [hlhs, hrhs]
      have hd01 : (x 1).2 - (x 0).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hd12 : (x 2).2 - (x 1).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hd20 : (x 0).2 - (x 2).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hneg1 := zmod_val_add_neg_of_ne_zero hd01
      have hneg2 := zmod_val_add_neg_of_ne_zero hd12
      have hneg3 := zmod_val_add_neg_of_ne_zero hd20
      have hsw_sum : zmodCircSum ((fun i ↦ (x i).2) ∘ Equiv.swap 0 1) +
          zmodCircSum (fun i ↦ (x i).2) = 3 * m := by
        simp only [zmodCircSum, Function.comp_apply, hs0, hs1, hs2]
        have e1 : (x 0).2 - (x 1).2 = -((x 1).2 - (x 0).2) := by abel
        have e2 : (x 2).2 - (x 0).2 = -((x 0).2 - (x 2).2) := by abel
        have e3 : (x 1).2 - (x 2).2 = -((x 2).2 - (x 1).2) := by abel
        rw [e1, e2, e3]
        omega
      rcases zmodCircSum_eq_m_or_two_m hm3 hz_inj with hm_eq | h2m_eq <;> omega
    · have hz01 : (x 1).2 - (x 0).2 ≠ 0 := by
        intro hsub
        have hz_eq : (x 0).2 = (x 1).2 := (sub_eq_zero.mp hsub).symm
        exact absurd (hinj (Prod.ext ha01 hz_eq)) (by decide)
      have ha10 : (x 1).1 = (x 0).1 := ha01.symm
      have ha02 : (x 0).1 ≠ (x 2).1 := fun h ↦ ha12 (ha01.symm.trans h)
      have hlhs : splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔
          zmodHalfPos ((x 0).2 - (x 1).2) := by
        unfold splicedSpherical3
        simp only [hinj_sw, not_true_eq_false, Function.comp_apply, hs0, hs1, hs2, false_or]
        exact ⟨fun h ↦ by
            rcases h with h | h | h | h | h
            · exact absurd ha10 h.1.1
            · exact h.2.2
            · exact absurd h.1 ha02
            · exact absurd h.1.symm ha12
            · exact absurd h.2.1 ha02,
          fun h ↦ Or.inr (Or.inl ⟨ha10, ha02, h⟩)⟩
      have hrhs : splicedSpherical3 KA x ↔ zmodHalfPos ((x 1).2 - (x 0).2) := by
        unfold splicedSpherical3
        simp only [hinj, not_true_eq_false, false_or]
        exact ⟨fun h ↦ by
            rcases h with h | h | h | h | h
            · exact absurd ha01 h.1.1
            · exact h.2.2
            · exact absurd h.1 ha12
            · exact absurd h.1.symm ha02
            · exact absurd h.2.1 ha12,
          fun h ↦ Or.inr (Or.inl ⟨ha01, ha12, h⟩)⟩
      have hneg : (x 0).2 - (x 1).2 = -((x 1).2 - (x 0).2) := by abel
      rw [hlhs, hrhs, hneg]
      exact zmodHalfPos_neg_iff hodd hz01
  · by_cases ha12 : (x 1).1 = (x 2).1
    · have hz12 : (x 2).2 - (x 1).2 ≠ 0 := by
        intro hsub
        have hz_eq : (x 1).2 = (x 2).2 := (sub_eq_zero.mp hsub).symm
        exact absurd (hinj (Prod.ext ha12 hz_eq)) (by decide)
      have ha21 : (x 2).1 = (x 1).1 := ha12.symm
      have ha20 : (x 2).1 ≠ (x 0).1 := fun h ↦ ha01 (h.symm.trans ha12.symm)
      have hlhs : splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔
          zmodHalfPos ((x 1).2 - (x 2).2) := by
        unfold splicedSpherical3
        simp only [hinj_sw, not_true_eq_false, Function.comp_apply, hs0, hs1, hs2, false_or]
        exact ⟨fun h ↦ by
            rcases h with h | h | h | h | h
            · exact absurd ha21 h.1.2.2
            · exact absurd h.1.symm ha01
            · exact absurd h.1.symm ha20
            · exact h.2.2
            · exact absurd h.1.symm ha01,
          fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ha21, Ne.symm ha01, h⟩)))⟩
      have hrhs : splicedSpherical3 KA x ↔ zmodHalfPos ((x 2).2 - (x 1).2) := by
        unfold splicedSpherical3
        simp only [hinj, not_true_eq_false, false_or]
        exact ⟨fun h ↦ by
            rcases h with h | h | h | h | h
            · exact absurd ha12 h.1.2.1
            · exact absurd h.1 ha01
            · exact h.2.2
            · exact absurd h.1 ha20
            · exact absurd h.1 ha01,
          fun h ↦ Or.inr (Or.inr (Or.inl ⟨ha12, ha20, h⟩))⟩
      have hneg : (x 1).2 - (x 2).2 = -((x 2).2 - (x 1).2) := by abel
      rw [hlhs, hrhs, hneg]
      exact zmodHalfPos_neg_iff hodd hz12
    · by_cases ha20 : (x 2).1 = (x 0).1
      · have hz20 : (x 0).2 - (x 2).2 ≠ 0 := by
          intro hsub
          have hz_eq : (x 2).2 = (x 0).2 := (sub_eq_zero.mp hsub).symm
          exact absurd (hinj (Prod.ext ha20 hz_eq)) (by decide)
        have ha02 : (x 0).1 = (x 2).1 := ha20.symm
        have hlhs : splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔
            zmodHalfPos ((x 2).2 - (x 0).2) := by
          unfold splicedSpherical3
          simp only [hinj_sw, not_true_eq_false, Function.comp_apply, hs0, hs1, hs2, false_or]
          exact ⟨fun h ↦ by
              rcases h with h | h | h | h | h
              · exact absurd ha02 h.1.2.1
              · exact absurd h.1.symm ha01
              · exact h.2.2
              · exact absurd h.1.symm ha12
              · exact absurd h.1.symm ha01,
            fun h ↦ Or.inr (Or.inr (Or.inl ⟨ha02, Ne.symm ha12, h⟩))⟩
        have hrhs : splicedSpherical3 KA x ↔ zmodHalfPos ((x 0).2 - (x 2).2) := by
          unfold splicedSpherical3
          simp only [hinj, not_true_eq_false, false_or]
          exact ⟨fun h ↦ by
              rcases h with h | h | h | h | h
              · exact absurd ha20 h.1.2.2
              · exact absurd h.1 ha01
              · exact absurd h.1 ha12
              · exact h.2.2
              · exact absurd h.1 ha01,
            fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨ha20, ha01, h⟩)))⟩
        have hneg : (x 2).2 - (x 0).2 = -((x 0).2 - (x 2).2) := by abel
        rw [hlhs, hrhs, hneg]
        exact zmodHalfPos_neg_iff hodd hz20
      · have ha_inj : Function.Injective (fun i ↦ (x i).1) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
        have hlhs : splicedSpherical3 KA (x ∘ Equiv.swap 0 1) ↔
            KA ((fun i ↦ (x i).1) ∘ Equiv.swap 0 1) := by
          unfold splicedSpherical3
          simp only [hinj_sw, not_true_eq_false, Function.comp_apply, hs0, hs1, hs2, false_or]
          exact ⟨fun h ↦ by
              rcases h with h | h | h | h | h
              · exact h.2
              · exact absurd h.1.symm ha01
              · exact absurd h.1.symm ha20
              · exact absurd h.1.symm ha12
              · exact absurd h.1.symm ha01,
            fun h ↦ Or.inl ⟨⟨Ne.symm ha01, Ne.symm ha20, Ne.symm ha12⟩, h⟩⟩
        have hrhs : splicedSpherical3 KA x ↔ KA (fun i ↦ (x i).1) := by
          unfold splicedSpherical3
          simp only [hinj, not_true_eq_false, false_or]
          exact ⟨fun h ↦ by
              rcases h with h | h | h | h | h
              · exact h.2
              · exact absurd h.1 ha01
              · exact absurd h.1 ha12
              · exact absurd h.1 ha20
              · exact absurd h.1 ha01,
            fun h ↦ Or.inl ⟨⟨ha01, ha12, ha20⟩, h⟩⟩
        rw [hlhs, hrhs]
        constructor
        · intro hsw hK
          exact ((hKA.swap_iff_not_injective (by decide : (0 : Fin 3) < 1) _).mp ⟨hK, hsw⟩) ha_inj
        · intro hnK
          exact (hKA.mem_or_swap (by decide : (0 : Fin 3) < 1) _).resolve_left hnK

private lemma splicedSpherical3_exists_update_injective {A : Type*} {m : ℕ}
    [NeZero m] (hm3 : 3 ≤ m) (hodd : Odd m) {KA : (Fin 3 → A) → Prop}
    (hKA : IsSphericalOrder (by omega) KA)
    {x : Fin 3 → A × ZMod m} (hinj : Function.Injective x) (hx : splicedSpherical3 KA x)
    (t : A × ZMod m) (ht : ∀ k : Fin 3, x k ≠ t) :
    ∃ i : Fin 3, splicedSpherical3 KA (Function.update x i t) := by
  have hrot_wlog : ∀ (σ : Equiv.Perm (Fin 3)), Equiv.Perm.sign σ = 1 →
      (∃ i : Fin 3, splicedSpherical3 KA (Function.update (x ∘ σ) i t)) →
      ∃ j : Fin 3, splicedSpherical3 KA (Function.update x j t) := by
    intro σ hσ ⟨i, hi⟩
    refine ⟨σ i, ?_⟩
    have heq : Function.update x (σ i) t = (Function.update (x ∘ σ) i t) ∘ σ.symm := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k = σ i
      · subst hk; simp
      · have hk' : σ.symm k ≠ i := fun h ↦ hk ((σ.symm_apply_eq.mp h).symm ▸ rfl)
        simp [Function.update_of_ne hk, Function.update_of_ne hk']
    rw [heq]
    have hinv_sign : Equiv.Perm.sign σ.symm = 1 := by
      change Equiv.Perm.sign σ⁻¹ = 1
      rw [map_inv, hσ, inv_one]
    exact splicedSpherical3_perm_even hKA σ.symm hinv_sign _ hi
  have hcase_two : ∀ (y : Fin 3 → A × ZMod m),
      Function.Injective y → (∀ k : Fin 3, y k ≠ t) →
      (y 0).1 = (y 1).1 → (y 1).1 ≠ (y 2).1 → zmodHalfPos ((y 1).2 - (y 0).2) →
      ∃ i : Fin 3, splicedSpherical3 KA (Function.update y i t) := by
    intro y hy_inj hyt hy01 hy12 hhalf
    have hy02 : (y 0).1 ≠ (y 2).1 := hy01.trans_ne hy12
    by_cases hta0 : t.1 = (y 0).1
    · have hzt0 : t.2 ≠ (y 0).2 := fun hz ↦ hyt 0 (Prod.ext hta0.symm hz.symm)
      have hzt1 : t.2 ≠ (y 1).2 := fun hz ↦ hyt 1 (Prod.ext (hy01.symm.trans hta0.symm) hz.symm)
      have hz01 : (y 0).2 ≠ (y 1).2 := fun hz ↦ absurd (hy_inj (Prod.ext hy01 hz)) (by decide)
      by_cases hu0 : zmodHalfPos ((y 1).2 - t.2)
      · refine ⟨0, Or.inr (Or.inr (Or.inl ?_))⟩
        simp [hta0, hy01, hy12, hu0]
      · by_cases hu1 : zmodHalfPos (t.2 - (y 0).2)
        · refine ⟨1, Or.inr (Or.inr (Or.inl ?_))⟩
          simp [hta0, hy02, hu1]
        · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
          have hz_inj : Function.Injective ![(y 0).2, (y 1).2, t.2] := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all
          have hd2_pos : zmodHalfPos (t.2 - (y 1).2) := by
            have hneg : (y 1).2 - t.2 = -(t.2 - (y 1).2) := by abel
            rw [hneg, zmodHalfPos_neg_iff hodd (sub_ne_zero.mpr hzt1), not_not] at hu0
            exact hu0
          have hd3_pos : zmodHalfPos ((y 0).2 - t.2) := by
            have hneg : t.2 - (y 0).2 = -((y 0).2 - t.2) := by abel
            rw [hneg, zmodHalfPos_neg_iff hodd (sub_ne_zero.mpr hzt0.symm), not_not] at hu1
            exact hu1
          have hsum_eq : zmodCircSum ![(y 0).2, (y 1).2, t.2] = m := by
            rcases zmodCircSum_eq_m_or_two_m hm3 hz_inj with hm_eq | h2m_eq
            · exact hm_eq
            · dsimp only [zmodCircSum] at h2m_eq
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2m_eq
              have hlt1 := hhalf.2; have hlt2 := hd2_pos.2; have hlt3 := hd3_pos.2
              omega
          have hupd_z : (fun i : Fin 3 ↦ (Function.update y 2 t i).2) =
              ![(y 0).2, (y 1).2, t.2] := by
            ext k; fin_cases k <;> rfl
          refine ⟨by simp [hy01], by simp [hta0, hy01], ?_⟩
          rwa [hupd_z]
    · by_cases hta2 : t.1 = (y 2).1
      · have hzt2 : t.2 ≠ (y 2).2 := fun hz ↦ hyt 2 (Prod.ext hta2.symm hz.symm)
        by_cases hpos : zmodHalfPos (t.2 - (y 2).2)
        · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
          simp [hta2, hy12.symm, hpos]
        · have hpos' : zmodHalfPos ((y 2).2 - t.2) := by
            have hneg : t.2 - (y 2).2 = -((y 2).2 - t.2) := by abel
            rw [hneg, zmodHalfPos_neg_iff hodd (sub_ne_zero.mpr hzt2.symm), not_not] at hpos
            exact hpos
          refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
          simp [hta2, hy02.symm, hpos']
      · rcases hKA.mem_or_swap (by decide : (0 : Fin 3) < 1) ![(y 0).1, t.1, (y 2).1] with h1 | h0
        · refine ⟨1, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
          · simp [Ne.symm hta0, hta2, hy02.symm]
          · have heq : (fun i : Fin 3 ↦ (Function.update y 1 t i).1) =
                ![(y 0).1, t.1, (y 2).1] := by
              ext k; fin_cases k <;> rfl
            rwa [heq]
        · have hta1 : t.1 ≠ (y 1).1 := fun h ↦ hta0 (h.trans hy01.symm)
          refine ⟨0, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
          · simp [hta1, hy12, Ne.symm hta2]
          · have heq : (fun i : Fin 3 ↦ (Function.update y 0 t i).1) =
                ![(y 0).1, t.1, (y 2).1] ∘ Equiv.swap 0 1 := by
              ext k; fin_cases k <;> simp [hy01, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
            rwa [heq]
  have hr0 : finRotate 3 0 = 1 := by decide
  have hr1 : finRotate 3 1 = 2 := by decide
  have hr2 : finRotate 3 2 = 0 := by decide
  rcases hx.resolve_left (not_not.mpr hinj) with h3dist | h2_01 | h2_12 | h2_20 | h1fib
  · by_cases ht_mem : t.1 = (x 0).1 ∨ t.1 = (x 1).1 ∨ t.1 = (x 2).1
    · have hsub1b : ∀ (y : Fin 3 → A × ZMod m),
          Function.Injective y → (∀ k : Fin 3, y k ≠ t) →
          (y 0).1 ≠ (y 1).1 → (y 1).1 ≠ (y 2).1 → (y 2).1 ≠ (y 0).1 → t.1 = (y 0).1 →
          ∃ i : Fin 3, splicedSpherical3 KA (Function.update y i t) := by
        intro y _ hyt hy01 _ hy20 hty0
        have hzt0 : t.2 ≠ (y 0).2 := fun hz ↦ hyt 0 (Prod.ext hty0.symm hz.symm)
        by_cases hpos : zmodHalfPos (t.2 - (y 0).2)
        · refine ⟨1, Or.inr (Or.inr (Or.inl ?_))⟩
          simp [hty0, Ne.symm hy20, hpos]
        · have hpos' : zmodHalfPos ((y 0).2 - t.2) := by
            have hneg : t.2 - (y 0).2 = -((y 0).2 - t.2) := by abel
            rw [hneg, zmodHalfPos_neg_iff hodd (sub_ne_zero.mpr hzt0.symm), not_not] at hpos
            exact hpos
          refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
          simp [hty0, hy01, hpos']
      rcases ht_mem with ht0 | ht1 | ht2
      · exact hsub1b x hinj ht h3dist.1.1 h3dist.1.2.1 h3dist.1.2.2 ht0
      · refine hrot_wlog (finRotate 3)
          ((sign_finRotate_eq_one_iff_odd (by omega)).mpr (by decide)) ?_
        refine hsub1b (x ∘ finRotate 3) (hinj.comp (finRotate 3).injective)
          (fun k ↦ ht (finRotate 3 k)) ?_ ?_ ?_ ?_ <;>
          simp [Function.comp_apply, hr0, hr1, hr2, h3dist.1.1, h3dist.1.2.1, h3dist.1.2.2, ht1]
      · refine hrot_wlog (finRotate 3 * finRotate 3) (by decide) ?_
        refine hsub1b (x ∘ ⇑(finRotate 3 * finRotate 3))
          (hinj.comp (finRotate 3 * finRotate 3).injective)
          (fun k ↦ ht ((finRotate 3 * finRotate 3) k)) ?_ ?_ ?_ ?_ <;>
          simp [Function.comp_apply, hr0, hr1, hr2, h3dist.1.1, h3dist.1.2.1, h3dist.1.2.2, ht2]
    · push Not at ht_mem
      obtain ⟨idx, hidx⟩ := hKA.exists_update (fun i ↦ (x i).1) h3dist.2 t.1
      refine ⟨idx, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · fin_cases idx <;>
          simp [h3dist.1.1, h3dist.1.2.1, h3dist.1.2.2,
            ht_mem.1, ht_mem.2.1, ht_mem.2.2,
            Ne.symm ht_mem.1, Ne.symm ht_mem.2.1, Ne.symm ht_mem.2.2]
      · have heq : (fun i ↦ (Function.update x idx t i).1) =
            Function.update (fun i ↦ (x i).1) idx t.1 := by
          ext k; by_cases hk : k = idx <;> simp [hk]
        rwa [heq]
  · exact hcase_two x hinj ht h2_01.1 h2_01.2.1 h2_01.2.2
  · refine hrot_wlog (finRotate 3) (by decide) ?_
    refine hcase_two (x ∘ finRotate 3) (hinj.comp (finRotate 3).injective)
      (fun k ↦ ht (finRotate 3 k)) ?_ ?_ ?_ <;>
      simp [Function.comp_apply, hr0, hr1, hr2, h2_12.1, h2_12.2.1, h2_12.2.2]
  · refine hrot_wlog (finRotate 3 * finRotate 3) (by decide) ?_
    refine hcase_two (x ∘ ⇑(finRotate 3 * finRotate 3))
      (hinj.comp (finRotate 3 * finRotate 3).injective)
      (fun k ↦ ht ((finRotate 3 * finRotate 3) k)) ?_ ?_ ?_ <;>
      simp [Function.comp_apply, hr0, hr1, hr2, h2_20.1, h2_20.2.1, h2_20.2.2]
  · have hz_inj : Function.Injective (fun i ↦ (x i).2) := fun i j hij ↦ hinj <| Prod.ext (by
      fin_cases i <;> fin_cases j <;> simp_all) hij
    by_cases hta0 : t.1 = (x 0).1
    · have hzt : ∀ k : Fin 3, (x k).2 ≠ t.2 := fun k hz ↦ ht k <| Prod.ext (by
        fin_cases k <;> simp_all) hz
      let u0 : Fin 3 → ZMod m := ![t.2, (x 1).2, (x 2).2]
      let u1 : Fin 3 → ZMod m := ![(x 0).2, t.2, (x 2).2]
      let u2 : Fin 3 → ZMod m := ![(x 0).2, (x 1).2, t.2]
      have hinj_vec3 : ∀ {a b c : ZMod m}, a ≠ b → a ≠ c → b ≠ c →
          Function.Injective ![a, b, c] := by
        intro a b c hab hac hbc i j hij
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        all_goals first
          | rfl
          | exact absurd hij hab
          | exact absurd hij.symm hab
          | exact absurd hij hac
          | exact absurd hij.symm hac
          | exact absurd hij hbc
          | exact absurd hij.symm hbc
      have hu0_inj : Function.Injective u0 :=
        hinj_vec3 (hzt 1).symm (hzt 2).symm (hz_inj.ne (by decide : (1 : Fin 3) ≠ 2))
      have hu1_inj : Function.Injective u1 :=
        hinj_vec3 (hzt 0) (hz_inj.ne (by decide : (0 : Fin 3) ≠ 2)) (hzt 2).symm
      have hu2_inj : Function.Injective u2 :=
        hinj_vec3 (hz_inj.ne (by decide : (0 : Fin 3) ≠ 1)) (hzt 0) (hzt 1)
      have hp0 := zmod_val_add_neg_of_ne_zero (sub_ne_zero.mpr (hzt 0))
      have hp1 := zmod_val_add_neg_of_ne_zero (sub_ne_zero.mpr (hzt 1))
      have hp2 := zmod_val_add_neg_of_ne_zero (sub_ne_zero.mpr (hzt 2))
      have h4m : zmodCircSum u0 + zmodCircSum u1 + zmodCircSum u2 = 4 * m := by
        dsimp only [zmodCircSum, u0, u1, u2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have e0 : t.2 - (x 0).2 = -((x 0).2 - t.2) := by abel
        have e1 : t.2 - (x 1).2 = -((x 1).2 - t.2) := by abel
        have e2 : t.2 - (x 2).2 = -((x 2).2 - t.2) := by abel
        rw [e0, e1, e2]
        have hsum_z := h1fib.2.2
        dsimp only [zmodCircSum] at hsum_z
        omega
      have hex_m : zmodCircSum u0 = m ∨ zmodCircSum u1 = m ∨ zmodCircSum u2 = m := by
        rcases zmodCircSum_eq_m_or_two_m hm3 hu0_inj with h0 | h0
        · exact Or.inl h0
        · rcases zmodCircSum_eq_m_or_two_m hm3 hu1_inj with h1 | h1
          · exact Or.inr (Or.inl h1)
          · rcases zmodCircSum_eq_m_or_two_m hm3 hu2_inj with h2 | h2
            · exact Or.inr (Or.inr h2)
            · omega
      rcases hex_m with hm0 | hm1 | hm2
      · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hta0, h1fib.1],
            by simp [h1fib.2.1], ?_⟩))))⟩
        have heq : (fun i : Fin 3 ↦ (Function.update x 0 t i).2) = u0 := by
          ext k; fin_cases k <;> rfl
        rwa [heq]
      · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [hta0],
            by simp [hta0, h1fib.1, h1fib.2.1], ?_⟩))))⟩
        have heq : (fun i : Fin 3 ↦ (Function.update x 1 t i).2) = u1 := by
          ext k; fin_cases k <;> rfl
        rwa [heq]
      · refine ⟨2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [h1fib.1],
            by
              simp only [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
              exact h1fib.1.symm.trans hta0.symm,
            ?_⟩))))⟩
        have heq : (fun i : Fin 3 ↦ (Function.update x 2 t i).2) = u2 := by
          ext k; fin_cases k <;> rfl
        rwa [heq]
    · have hta1 : t.1 ≠ (x 1).1 := fun h ↦ hta0 (h.trans h1fib.1.symm)
      have hta2 : t.1 ≠ (x 2).1 := fun h ↦ hta1 (h.trans h1fib.2.1.symm)
      have hd01 : (x 1).2 - (x 0).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hd12 : (x 2).2 - (x 1).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hd20 : (x 0).2 - (x 2).2 ≠ 0 := sub_ne_zero.mpr (hz_inj.ne (by decide))
      have hex_half : zmodHalfPos ((x 1).2 - (x 0).2) ∨ zmodHalfPos ((x 2).2 - (x 1).2) ∨
          zmodHalfPos ((x 0).2 - (x 2).2) := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨hn1, hn2, hn3⟩
        unfold zmodHalfPos at hn1 hn2 hn3
        simp only [ne_eq, hd01, hd12, hd20, not_false_eq_true, true_and, not_lt] at hn1 hn2 hn3
        have hsum_z := h1fib.2.2
        dsimp only [zmodCircSum] at hsum_z
        omega
      rcases hex_half with hh1 | hh2 | hh3
      · refine ⟨2, Or.inr (Or.inr (Or.inl ?_))⟩
        simp [h1fib.1, Ne.symm hta1, hh1]
      · refine ⟨0, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
        simp [h1fib.2.1, Ne.symm hta2, hh2]
      · refine ⟨1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
        exact ⟨h1fib.2.1.symm.trans h1fib.1.symm, Ne.symm hta0, hh3⟩

private lemma exists_even_conj_swap_fin3 :
    ∀ i j : Fin 3, i < j →
      ∃ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 ∧
        Equiv.swap i j = σ * Equiv.swap 0 1 * σ⁻¹ := by decide

/-- **Odd-Cyclic Splicing Theorem for $3$-Spherical Orderability**:
for any additive group `A` with `3 ∈ addSphericalSpectrum A` and any odd integer `m ≥ 3`,
`3 ∈ addSphericalSpectrum (A × ZMod m)`. -/
theorem mem_addSphericalSpectrum_three_prod_zmod_odd {A : Type*} [AddGroup A] {m : ℕ}
    (hA : 3 ∈ addSphericalSpectrum A) (hm3 : 3 ≤ m) (hodd : Odd m) :
    3 ∈ addSphericalSpectrum (A × ZMod m) := by
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨_, KA, hKA⟩ := hA
  let K : (Fin 3 → A × ZMod m) → Prop := splicedSpherical3 KA
  have hswap_any : ∀ {i j : Fin 3}, i < j → ∀ x : Fin 3 → A × ZMod m,
      Function.Injective x → (K (x ∘ Equiv.swap i j) ↔ ¬ K x) := by
    intro i j hij x hinj
    obtain ⟨σ, hσ, hsw_eq⟩ := exists_even_conj_swap_fin3 i j hij
    have hσ_inv : Equiv.Perm.sign σ⁻¹ = 1 := by rw [map_inv, hσ, inv_one]
    have hK_σ : K (x ∘ σ) ↔ K x :=
      ⟨fun h ↦ by
        have := splicedSpherical3_perm_even hKA.isSphericalOrder σ⁻¹ hσ_inv (x ∘ σ) h
        simpa [Function.comp_def] using this,
        splicedSpherical3_perm_even hKA.isSphericalOrder σ hσ x⟩
    have hK_sw_σ : K (x ∘ Equiv.swap i j) ↔ K ((x ∘ σ) ∘ Equiv.swap 0 1) := by
      rw [hsw_eq]
      have heq1 : x ∘ ((σ * Equiv.swap 0 1 * σ⁻¹ : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) =
          ((x ∘ σ) ∘ Equiv.swap 0 1) ∘ ⇑σ⁻¹ := by
        funext k; simp [Function.comp_apply]
      rw [heq1]
      exact ⟨fun h ↦ by
        have := splicedSpherical3_perm_even hKA.isSphericalOrder σ hσ _ h
        simpa [Function.comp_def] using this,
        splicedSpherical3_perm_even hKA.isSphericalOrder σ⁻¹ hσ_inv _⟩
    rw [hK_sw_σ]
    dsimp only [K]
    rw [splicedSpherical3_swap01_iff_of_injective hm3 hodd hKA.isSphericalOrder
      (hinj.comp σ.injective)]
    exact not_congr hK_σ
  have hord : IsSphericalOrder (by omega) K :=
    { perm_even := splicedSpherical3_perm_even hKA.isSphericalOrder
      swap_iff_not_injective := fun {i j} hij x ↦ by
        constructor
        · rintro ⟨h1, h2⟩ hinj
          exact ((hswap_any hij x hinj).mp h2) h1
        · intro hninj
          exact ⟨Or.inl hninj,
            Or.inl fun hinj ↦ hninj (hinj.of_comp_right (Equiv.swap i j).surjective)⟩
      exists_update := fun x hx t ↦ by
        by_cases hinj : Function.Injective x
        · by_cases ht : ∃ k : Fin 3, x k = t
          · obtain ⟨k, rfl⟩ := ht
            obtain ⟨j, hjk⟩ : ∃ j : Fin 3, j ≠ k :=
              if hk0 : k = 0 then ⟨1, by rw [hk0]; decide⟩ else ⟨0, Ne.symm hk0⟩
            refine ⟨j, Or.inl fun hinj' ↦ hjk (hinj' ?_)⟩
            simp [Function.update_of_ne hjk.symm]
          · push Not at ht
            exact splicedSpherical3_exists_update_injective hm3 hodd hKA.isSphericalOrder
              hinj hx t ht
        · obtain ⟨u, v, huv_eq, huv_ne⟩ : ∃ u v : Fin 3, x u = x v ∧ u ≠ v := by
            by_contra hall; push Not at hall; exact hinj fun u v h ↦ hall u v h
          have hmem : K (Function.update x u t) ∨
              K ((Function.update x u t) ∘ Equiv.swap u v) := by
            by_cases hinj_u : Function.Injective (Function.update x u t)
            · rcases lt_trichotomy u v with hlt | heq | hgt
              · by_cases hKu : K (Function.update x u t)
                · exact Or.inl hKu
                · exact Or.inr ((hswap_any hlt _ hinj_u).mpr hKu)
              · exact absurd heq huv_ne
              · rw [Equiv.swap_comm]
                by_cases hKu : K (Function.update x u t)
                · exact Or.inl hKu
                · exact Or.inr ((hswap_any hgt _ hinj_u).mpr hKu)
            · exact Or.inl (Or.inl hinj_u)
          have hswap_upd : (Function.update x u t) ∘ Equiv.swap u v = Function.update x v t := by
            funext k
            simp only [Function.comp_apply]
            by_cases hku : k = u
            · subst hku
              rw [Equiv.swap_apply_left, Function.update_of_ne huv_ne.symm,
                Function.update_of_ne huv_ne, huv_eq]
            · by_cases hkv : k = v
              · subst hkv; simp
              · rw [Equiv.swap_apply_of_ne_of_ne hku hkv, Function.update_of_ne hku,
                  Function.update_of_ne hkv]
          rw [hswap_upd] at hmem
          rcases hmem with hu | hv
          · exact ⟨u, hu⟩
          · exact ⟨v, hv⟩
      mem_or_swap := fun {i j} hij x ↦ by
        by_cases hinj : Function.Injective x
        · by_cases hKx : K x
          · exact Or.inl hKx
          · exact Or.inr ((hswap_any hij x hinj).mpr hKx)
        · exact Or.inl (Or.inl hinj) }
  refine ⟨by omega, K, ⟨hord, fun x b hx ↦ ?_, fun x b hx ↦ ?_⟩⟩
  · rcases hx with hninj | h1 | h2 | h3 | h4 | h5
    · exact Or.inl fun hinj ↦ hninj fun i j h ↦ hinj (congrArg (· + b) h)
    · refine Or.inr (Or.inl ⟨?_, hKA.add_right (fun i ↦ (x i).1) b.1 h1.2⟩)
      simp [h1.1.1, h1.1.2.1, h1.1.2.2]
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp [h2.1, h2.2.1, add_sub_add_right_eq_sub, h2.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      simp [h3.1, h3.2.1, add_sub_add_right_eq_sub, h3.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      simp [h4.1, h4.2.1, add_sub_add_right_eq_sub, h4.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      simpa [zmodCircSum, h5.1, h5.2.1, add_sub_add_right_eq_sub] using h5.2.2
  · rcases hx with hninj | h1 | h2 | h3 | h4 | h5
    · exact Or.inl fun hinj ↦ hninj fun i j h ↦ hinj (congrArg (b + ·) h)
    · refine Or.inr (Or.inl ⟨?_, hKA.add_left (fun i ↦ (x i).1) b.1 h1.2⟩)
      simp [h1.1.1, h1.1.2.1, h1.1.2.2]
    · refine Or.inr (Or.inr (Or.inl ?_))
      simp [h2.1, h2.2.1, add_sub_add_left_eq_sub, h2.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      simp [h3.1, h3.2.1, add_sub_add_left_eq_sub, h3.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      simp [h4.1, h4.2.1, add_sub_add_left_eq_sub, h4.2.2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      simpa [zmodCircSum, h5.1, h5.2.1, add_sub_add_left_eq_sub] using h5.2.2

/-- Splicing a bi-orderable group `Γ` with any single cyclic group `Multiplicative (ZMod N)`
(`1 ≤ N`) yields a bi-circularly orderable group, hence `3 ∈ sphericalSpectrum`. -/
private lemma mem_sphericalSpectrum_three_prod_zmod_of_biOrderable {Γ : Type*} [Group Γ]
    (hΓ : Group.IsBiOrderable Γ) {N : ℕ} [NeZero N] :
    3 ∈ sphericalSpectrum (Γ × Multiplicative (ZMod N)) := by
  obtain ⟨l, hL, hR⟩ := Group.isBiOrderable_iff_exists_mulMono.mp hΓ
  let _ : LinearOrder Γ := l
  have _ : MulLeftMono Γ := hL
  have _ : MulRightMono Γ := hR
  let ι : Γ × Multiplicative (ZMod N) →* Γ × Circle :=
    (MonoidHom.id Γ).prodMap ZMod.toCircle.toMonoidHom
  have hι_inj : Function.Injective ι := by
    rintro ⟨g₁, z₁⟩ ⟨g₂, z₂⟩ h
    obtain ⟨hg, hz⟩ := Prod.mk.inj h
    refine Prod.ext hg (Multiplicative.toAdd.injective ?_)
    exact ZMod.injective_toCircle hz
  have hbi_circ : Order.Circular.IsBiCircularlyOrderable (Γ × Circle) :=
    ⟨Order.Circular.prodCircleCocycle Γ,
      Order.Circular.isBiInvariantCircularOrder_prodCircleCocycle Γ⟩
  exact mem_sphericalSpectrum_three_of_isBiCircularlyOrderable (hbi_circ.of_injective ι hι_inj)

private lemma mem_sphericalSpectrum_three_prod_zmod_odd {G : Type*} [Group G]
    (hG : 3 ∈ sphericalSpectrum G) {m : ℕ} (hm1 : 1 ≤ m) (hodd : Odd m) :
    3 ∈ sphericalSpectrum (G × Multiplicative (ZMod m)) := by
  rcases eq_or_lt_of_le hm1 with rfl | hgt1
  · have _ : Subsingleton (Multiplicative (ZMod 1)) :=
      ⟨fun a b ↦ Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
    let proj : G × Multiplicative (ZMod 1) →* G := MonoidHom.fst G _
    have hinj : Function.Injective proj := fun p q hpq ↦ Prod.ext hpq (Subsingleton.elim _ _)
    exact sphericalSpectrum_antitone_of_injective proj hinj hG
  · have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hodd; omega
    have hA : 3 ∈ addSphericalSpectrum (Additive G) := by
      rw [addSphericalSpectrum_eq]
      let e : Multiplicative (Additive G) ≃* G := MulEquiv.refl G
      exact sphericalSpectrum_antitone_of_injective e.toMonoidHom e.injective hG
    have hprod := mem_addSphericalSpectrum_three_prod_zmod_odd hA hm3 hodd
    rw [addSphericalSpectrum_eq] at hprod
    let iso : G × Multiplicative (ZMod m) ≃* Multiplicative (Additive G × ZMod m) :=
      { toFun := fun p ↦ Multiplicative.ofAdd (Additive.ofMul p.1, Multiplicative.toAdd p.2)
        invFun := fun q ↦ (Additive.toMul (Multiplicative.toAdd q).1,
          Multiplicative.ofAdd (Multiplicative.toAdd q).2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact sphericalSpectrum_antitone_of_injective iso.toMonoidHom iso.injective hprod

/-- **Sharp Repaired `Corollary \label{cor_circ_cr2}` (`main.tex:322–324`, Multiplicative Form)**:
an abelian group `G` is $3$-spherically orderable (`3 ∈ sphericalSpectrum G`) if and only if `G`
contains **at most one element of order $2$**
(`∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b`). -/
theorem mem_sphericalSpectrum_three_commGroup_iff (G : Type*) [CommGroup G] :
    3 ∈ sphericalSpectrum G ↔
      ∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b := by
  refine ⟨fun h3 a b ha hb ↦ eq_one_or_eq_of_sq_eq_one_of_mem_sphericalSpectrum_three h3 ha hb,
    fun huniq ↦ ?_⟩
  refine mem_sphericalSpectrum_of_fg_subgroups (by omega) fun H hH_fg ↦ ?_
  have _ : Group.FG H := hH_fg
  have hH_uniq : ∀ a b : H, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b := by
    intro a b ha hb
    rcases huniq a.1 b.1 (congrArg Subtype.val ha) (congrArg Subtype.val hb) with h1 | h2 | h3
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Or.inl (Subtype.ext h2))
    · exact Or.inr (Or.inr (Subtype.ext h3))
  obtain ⟨ι, j, _, _, p, hp, e, ⟨iso⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  classical
  let P := ((k : j) → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))
  have hP_uniq : ∀ a b : P, a ^ 2 = 1 → b ^ 2 = 1 → a = 1 ∨ b = 1 ∨ a = b := by
    intro a b ha hb
    have ha' : (iso.symm a) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    have hb' : (iso.symm b) ^ 2 = 1 := by rw [← map_pow, hb, map_one]
    rcases hH_uniq _ _ ha' hb' with h1 | h2 | h3
    · exact Or.inl (iso.symm.injective (h1.trans (map_one iso.symm).symm))
    · exact Or.inr (Or.inl (iso.symm.injective (h2.trans (map_one iso.symm).symm)))
    · exact Or.inr (Or.inr (iso.symm.injective h3))
  have htwo_sub : ∀ i₁ i₂ : ι, p i₁ = 2 → e i₁ ≠ 0 → p i₂ = 2 → e i₂ ≠ 0 → i₁ = i₂ := by
    intro i₁ i₂ hp1 he1 hp2 he2
    by_contra hne
    let invElem : ∀ i : ι, p i = 2 → e i ≠ 0 → P := fun i hpi hei ↦
      (1, Pi.mulSingle i (Multiplicative.ofAdd ((2 ^ (e i - 1) : ℕ) : ZMod (p i ^ e i))))
    have hinv_prop : ∀ i : ι, ∀ (hpi : p i = 2) (hei : e i ≠ 0),
        (invElem i hpi hei) ^ 2 = 1 ∧ invElem i hpi hei ≠ 1 := by
      intro i hpi hei
      have hpow_eq : p i ^ e i = 2 * 2 ^ (e i - 1) := by
        rw [hpi]
        conv_lhs => rw [show e i = (e i - 1) + 1 by omega, pow_succ']
      have hpos_pow : 0 < 2 ^ (e i - 1) := pow_pos (by omega) _
      have _ : NeZero (p i ^ e i) := ⟨by omega⟩
      constructor
      · refine Prod.ext (one_pow 2) (funext fun k ↦ ?_)
        change (@Pi.mulSingle ι (fun r ↦ Multiplicative (ZMod (p r ^ e r))) _ _ i
          (Multiplicative.ofAdd ((2 ^ (e i - 1) : ℕ) : ZMod (p i ^ e i))) k) ^ 2 = 1
        by_cases hki : k = i
        · subst hki
          rw [Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hpow_eq,
            ZMod.natCast_self, ofAdd_zero]
        · rw [Pi.mulSingle_eq_of_ne hki, one_pow]
      · intro heq1
        have hproj := congrFun (congrArg Prod.snd heq1) i
        have hval0 : ((2 ^ (e i - 1) : ℕ) : ZMod (p i ^ e i)) = 0 :=
          Multiplicative.ofAdd.injective (by simpa [invElem] using hproj)
        have hlt : 2 ^ (e i - 1) < p i ^ e i := by omega
        have := congrArg ZMod.val hval0
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this
        omega
    obtain ⟨hsq1, hne1⟩ := hinv_prop i₁ hp1 he1
    obtain ⟨hsq2, hne2⟩ := hinv_prop i₂ hp2 he2
    rcases hP_uniq _ _ hsq1 hsq2 with hc | hc | hc
    · exact hne1 hc
    · exact hne2 hc
    · have h1 : (invElem i₁ hp1 he1).2 i₁ = (invElem i₂ hp2 he2).2 i₁ :=
        congrFun (congrArg Prod.snd hc) i₁
      simp only [invElem, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at h1
      apply hne1
      refine Prod.ext rfl (funext fun k ↦ ?_)
      by_cases hk : k = i₁
      · subst hk; simpa [invElem] using h1
      · simp [invElem, hk]
  have hfree_bi : Group.IsBiOrderable (j → Multiplicative ℤ) :=
    isBiOrderable_pi_finite Group.isBiOrderable_multiplicative_int
  have hall_odd : ∀ i : ι, ¬ (p i = 2 ∧ e i ≠ 0) → 1 ≤ p i ^ e i ∧ Odd (p i ^ e i) := by
    intro i hnot
    by_cases hei : e i = 0
    · simp [hei]
    · have hp_ne2 : p i ≠ 2 := fun h2 ↦ hnot ⟨h2, hei⟩
      have hp_odd : Odd (p i) := (hp i).odd_of_ne_two hp_ne2
      exact ⟨Nat.one_le_pow _ _ (hp i).pos, hp_odd.pow⟩
  have hind_odd : ∀ (B : Type) [Group B], 3 ∈ sphericalSpectrum B →
      ∀ (S : Finset ι), (∀ i ∈ S, 1 ≤ p i ^ e i ∧ Odd (p i ^ e i)) →
      3 ∈ sphericalSpectrum (B × ((i : ↥S) → Multiplicative (ZMod (p i.1 ^ e i.1)))) := by
    intro B _ hB S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have _ : Subsingleton ((i : ↥(∅ : Finset ι)) → Multiplicative (ZMod (p i.1 ^ e i.1))) :=
        ⟨fun f g ↦ funext fun ⟨_, hm⟩ ↦ False.elim (Finset.notMem_empty _ hm)⟩
      let proj : B × ((i : ↥(∅ : Finset ι)) → Multiplicative (ZMod (p i.1 ^ e i.1))) →* B :=
        MonoidHom.fst _ _
      exact sphericalSpectrum_antitone_of_injective proj
        (fun u v h ↦ Prod.ext h (Subsingleton.elim _ _)) hB
    | @insert a s has ih =>
      intro hS_odd
      have ha_odd := hS_odd a (Finset.mem_insert_self a s)
      have hs_odd : ∀ i ∈ s, 1 ≤ p i ^ e i ∧ Odd (p i ^ e i) :=
        fun i hi ↦ hS_odd i (Finset.mem_insert_of_mem hi)
      have hBs := ih hs_odd
      have hprod := mem_sphericalSpectrum_three_prod_zmod_odd hBs ha_odd.1 ha_odd.2
      let emb : B × ((i : ↥(insert a s)) → Multiplicative (ZMod (p i.1 ^ e i.1))) →*
          (B × ((i : ↥s) → Multiplicative (ZMod (p i.1 ^ e i.1)))) ×
            Multiplicative (ZMod (p a ^ e a)) :=
        { toFun := fun q ↦ ((q.1, fun i ↦ q.2 ⟨i.1, Finset.mem_insert_of_mem i.2⟩),
            q.2 ⟨a, Finset.mem_insert_self a s⟩)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hemb_inj : Function.Injective emb := by
        rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h
        obtain ⟨hb_s, hfa⟩ := Prod.mk.inj h
        obtain ⟨hb, hfs⟩ := Prod.mk.inj hb_s
        refine Prod.ext hb (funext fun ⟨k, hk⟩ ↦ ?_)
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact hfa
        · exact congrFun hfs ⟨k, hks⟩
      exact sphericalSpectrum_antitone_of_injective emb hemb_inj hprod
  have hP3 : 3 ∈ sphericalSpectrum P := by
    by_cases hex2 : ∃ i₀ : ι, p i₀ = 2 ∧ e i₀ ≠ 0
    · obtain ⟨i₀, hp0, he0⟩ := hex2
      have _ : NeZero (p i₀ ^ e i₀) := ⟨pow_ne_zero _ (hp i₀).ne_zero⟩
      let B₀ := ((k : j) → Multiplicative ℤ) × Multiplicative (ZMod (p i₀ ^ e i₀))
      have hB0 : 3 ∈ sphericalSpectrum B₀ :=
        mem_sphericalSpectrum_three_prod_zmod_of_biOrderable hfree_bi
      let S₀ : Finset ι := Finset.univ.erase i₀
      have hS0_odd : ∀ i ∈ S₀, 1 ≤ p i ^ e i ∧ Odd (p i ^ e i) := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        exact hall_odd i fun ⟨hpi, hei⟩ ↦ hne (htwo_sub i i₀ hpi hei hp0 he0)
      have hBS := hind_odd B₀ hB0 S₀ hS0_odd
      let emb : P →* B₀ × ((i : ↥S₀) → Multiplicative (ZMod (p i.1 ^ e i.1))) :=
        { toFun := fun q ↦ ((q.1, q.2 i₀), fun i ↦ q.2 i.1)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hemb_inj : Function.Injective emb := by
        rintro ⟨g₁, f₁⟩ ⟨g₂, f₂⟩ h
        obtain ⟨hb0, hfs⟩ := Prod.mk.inj h
        obtain ⟨hg, hfi0⟩ := Prod.mk.inj hb0
        refine Prod.ext hg (funext fun k ↦ ?_)
        by_cases hk : k = i₀
        · subst hk; exact hfi0
        · exact congrFun hfs ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
      exact sphericalSpectrum_antitone_of_injective emb hemb_inj hBS
    · push Not at hex2
      have hB_free : 3 ∈ sphericalSpectrum ((k : j) → Multiplicative ℤ) :=
        (isTotallySphericallyOrderable_of_isBiOrderable hfree_bi).symm.subset (by omega : 2 ≤ 3)
      have hS_odd : ∀ i ∈ (Finset.univ : Finset ι), 1 ≤ p i ^ e i ∧ Odd (p i ^ e i) :=
        fun i _ ↦ hall_odd i fun ⟨h2, he⟩ ↦ he (hex2 i h2)
      have hBS := hind_odd ((k : j) → Multiplicative ℤ) hB_free Finset.univ hS_odd
      let emb : P →* ((k : j) → Multiplicative ℤ) ×
          ((i : ↥(Finset.univ : Finset ι)) → Multiplicative (ZMod (p i.1 ^ e i.1))) :=
        { toFun := fun q ↦ (q.1, fun i ↦ q.2 i.1)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hemb_inj : Function.Injective emb := by
        rintro ⟨g₁, f₁⟩ ⟨g₂, f₂⟩ h
        obtain ⟨hg, hf⟩ := Prod.mk.inj h
        exact Prod.ext hg (funext fun k ↦ congrFun hf ⟨k, Finset.mem_univ k⟩)
      exact sphericalSpectrum_antitone_of_injective emb hemb_inj hBS
  exact sphericalSpectrum_antitone_of_injective iso.toMonoidHom iso.injective hP3

/-- **Sharp Repaired `Corollary \label{cor_circ_cr2}` (`main.tex:322–324`, Additive Form)**:
an additive abelian group `G` is $3$-spherically orderable (`3 ∈ addSphericalSpectrum G`) if and
only if `G` contains **at most one element of order $2$**
(`∀ a b : G, 2 • a = 0 → 2 • b = 0 → a = 0 ∨ b = 0 ∨ a = b`). -/
theorem mem_addSphericalSpectrum_three_addCommGroup_iff (G : Type*) [AddCommGroup G] :
    3 ∈ addSphericalSpectrum G ↔
      ∀ a b : G, 2 • a = 0 → 2 • b = 0 → a = 0 ∨ b = 0 ∨ a = b := by
  rw [addSphericalSpectrum_eq, mem_sphericalSpectrum_three_commGroup_iff (Multiplicative G)]
  constructor
  · intro h a b ha hb
    have ha' : (Multiplicative.ofAdd a) ^ 2 = 1 := by rw [← ofAdd_nsmul, ha, ofAdd_zero]
    have hb' : (Multiplicative.ofAdd b) ^ 2 = 1 := by rw [← ofAdd_nsmul, hb, ofAdd_zero]
    rcases h _ _ ha' hb' with h1 | h2 | h3
    · exact Or.inl (Multiplicative.ofAdd.injective h1)
    · exact Or.inr (Or.inl (Multiplicative.ofAdd.injective h2))
    · exact Or.inr (Or.inr (Multiplicative.ofAdd.injective h3))
  · intro h a b ha hb
    have ha' : 2 • Multiplicative.toAdd a = 0 := by
      simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd ha
    have hb' : 2 • Multiplicative.toAdd b = 0 := by
      simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hb
    rcases h _ _ ha' hb' with h1 | h2 | h3
    · exact Or.inl (Multiplicative.toAdd.injective h1)
    · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h2))
    · exact Or.inr (Or.inr (Multiplicative.toAdd.injective h3))

/-- Every abelian group without $2$-torsion (`∀ a : G, a ^ 2 = 1 → a = 1`) is $3$-spherically
orderable (`3 ∈ sphericalSpectrum G`). -/
theorem mem_sphericalSpectrum_three_of_commGroup_no_two_torsion {G : Type*} [CommGroup G]
    (hno2 : ∀ a : G, a ^ 2 = 1 → a = 1) : 3 ∈ sphericalSpectrum G :=
  (mem_sphericalSpectrum_three_commGroup_iff G).mpr fun a _ ha _ ↦ Or.inl (hno2 a ha)

end Papers.arxiv_2407_13600
