module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Ross, "Egyptian fractions on
   groups", arXiv:2410.24165, https://arxiv.org/abs/2410.24165. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Saturation.TopologicalMonad
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2410_24165.Defs

/-!
# Topological Results on Generalized Egyptian Fractions in Groups

This module formalizes the topological results from Sections 2 and 4 of David A. Ross,
"Egyptian fractions on groups" (`arXiv:2410.24165`), on potentially non-abelian Hausdorff
topological groups.

## Main declarations

- `propSTD0`: every element of `*T` for an LCF0 set `T` either belongs to the standard
  image of `T` or is infinitesimally close to `0`.
- `mem_nearstandard_and_st_mem_zeroInsert`: every element of `*(T')` is nearstandard with
  standard part in `T' = T ∪ {0}`.
- `thmCPCT`: compactness of `E'_n = T'_0 + ⋯ + T'_{n-1}` (proved for all `n : ℕ`).
- `lemmaNWD0`, `thmNWD`: if `E` is nowhere dense and `T` is LCF0, then `E + T` is nowhere
  dense (without requiring `T` to be nowhere dense), and hence `E_n` is nowhere dense for
  `n > 0` when each `T_k` is LCF0 and nowhere dense.
- `not_isNowhereDense_egyptianSum_int_singleton`: sharpness example on `G = ℤ` with
  `T_k = {1}` showing `E_n = {n}` need not be nowhere dense without the nowhere-dense
  hypothesis on `T_k`.
- `thmE3finite`: every `g : G` (in particular `g ∈ E_3`) has finitely many representations
  in `E_3`, or lies in `T_0 ∪ T_1 ∪ T_2`, or equals `0`.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Sections 2 and 4:
  - Proposition `\label{STD0}` (`main.tex:278-282`): `propSTD0`.
  - Theorem `\label{ThmCPCT}` (`main.tex:129-130, 285-299`): `thmCPCT`.
  - Integer counterexample remark (`main.tex:151`):
    `not_isNowhereDense_egyptianSum_int_singleton`.
  - Lemma `\label{NWD0}` (`main.tex:333-343`): `lemmaNWD0`.
  - Theorem `\label{NWD}` (`main.tex:154-155, 345`): `thmNWD`.
  - Theorem `\label{E3finite}` (`main.tex:162-163, 302-312`): `thmE3finite`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2410_24165

open Filter Set Topology Ultrafilter
open scoped Pointwise

universe u v

section StandardPartLCF0

/-- If `T` is locally cofinite at `0` and `x ∈ *T` is not a standard element of `T`, then
`x` lies in the monad `μ(0)`. -/
theorem mem_monadSet_zero_of_starSet_notMem_image {I : Type v} {U : Ultrafilter I}
    {G : Type u} [Zero G] [TopologicalSpace G] {T : Set G}
    (hT : IsLocallyCofiniteAtZero T) {x : Germ (U : Filter I) G}
    (hx : x ∈ U.starSet T)
    (hx_not : x ∉ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T) :
    x ∈ U.monadSet (0 : G) := by
  refine (U.mem_monadSet_iff).mpr fun u hu h0u ↦ ?_
  have hfin : (T \ u).Finite := hT.sdiff_finite hu h0u
  have hx_not_sdiff : x ∉ U.starSet (T \ u) := by
    rw [U.starSet_eq_image_of_finite hfin]
    rintro ⟨g, hg, rfl⟩
    exact hx_not ⟨g, hg.1, rfl⟩
  rw [U.starSet_sdiff] at hx_not_sdiff
  by_contra hxu
  exact hx_not_sdiff ⟨hx, hxu⟩

/-- For an LCF0 subset `T ⊆ G`, every `x ∈ *T` either lies in the standard image of `T`
or satisfies `x ≈ 0`. -/
theorem propSTD0 {I : Type v} {U : Ultrafilter I} {G : Type u}
    [AddGroup G] [TopologicalSpace G] [T2Space G] {T : Set G}
    (hT : IsLocallyCofiniteAtZero T) {x : Germ (U : Filter I) G}
    (hx : x ∈ U.starSet T) :
    x ∈ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T ∨
      U.InfinitesimallyClose x (0 : Germ (U : Filter I) G) := by
  by_cases hx_mem : x ∈ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T
  · exact Or.inl hx_mem
  · exact Or.inr ((U.infinitesimallyClose_zero_iff_mem_monadSet_zero).mpr
      (mem_monadSet_zero_of_starSet_notMem_image hT hx hx_mem))

/-- Every element `x ∈ *(T')` is nearstandard with `st(x) ∈ T' = T ∪ {0}`. -/
theorem mem_nearstandard_and_st_mem_zeroInsert {I : Type v} {U : Ultrafilter I}
    {G : Type u} [Zero G] [TopologicalSpace G] [T2Space G] {T : Set G}
    (hT : IsLocallyCofiniteAtZero T) {x : Germ (U : Filter I) G}
    (hx : x ∈ U.starSet (zeroInsert T)) :
    x ∈ U.nearstandard G ∧ U.st x ∈ zeroInsert T := by
  rw [zeroInsert_def, U.starSet_insert] at hx
  rcases hx with rfl | hxT
  · exact ⟨U.const_mem_nearstandard 0, by simp⟩
  · by_cases hx_mem : x ∈ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T
    · rcases hx_mem with ⟨g, hgT, rfl⟩
      exact ⟨U.const_mem_nearstandard g, by simp [hgT]⟩
    · have hx0 : x ∈ U.monadSet (0 : G) :=
        mem_monadSet_zero_of_starSet_notMem_image hT hxT hx_mem
      exact ⟨U.mem_nearstandard_of_mem_monadSet hx0,
        by simp [U.st_of_mem_monadSet hx0]⟩

end StandardPartLCF0

section CompactnessAndNowhereDense

private lemma isNowhereDense_add_finite {G : Type u} [AddGroup G] [TopologicalSpace G]
    [ContinuousAdd G] {E F : Set G}
    (hE : IsNowhereDense E) (hF : F.Finite) : IsNowhereDense (E + F) := by
  have hunion : E + F = ⋃ t ∈ hF.toFinset, (fun x : G ↦ x + t) '' E := by
    ext z
    simp only [Set.mem_add, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_image]
    constructor
    · rintro ⟨e, he, t, ht, rfl⟩
      exact ⟨t, ht, e, he, rfl⟩
    · rintro ⟨t, ht, e, he, rfl⟩
      exact ⟨e, he, t, ht, rfl⟩
  rw [hunion]
  refine IsNowhereDense.biUnion fun t _ ↦ ?_
  exact (Homeomorph.addRight t).isInducing.isNowhereDense_image hE

variable {G : Type u} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]

/-- For any `n : ℕ` and LCF0 subsets `T_0, …, T_{n-1} ⊆ G`, the zero-augmented sumset
`E'_n = T'_0 + ⋯ + T'_{n-1}` is compact. -/
theorem thmCPCT {n : ℕ} {T : Fin n → Set G}
    (hT : ∀ k, IsLocallyCofiniteAtZero (T k)) :
    IsCompact (egyptianPrimeSum T) := by
  let U := Ultrafilter.saturatedUltrafilter G
  have hU := Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter G
  refine hU.isCompact_of_forall_mem_starSet_exists_mem_monadSet fun x hx ↦ ?_
  rw [egyptianPrimeSum_def, egyptianSum_def, U.starSet_ofFn_sum] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hy_ns : ∀ k, y k ∈ U.nearstandard G :=
    fun k ↦ (mem_nearstandard_and_st_mem_zeroInsert (hT k) (hy k)).1
  have hy_st : ∀ k, U.st (y k) ∈ zeroInsert (T k) :=
    fun k ↦ (mem_nearstandard_and_st_mem_zeroInsert (hT k) (hy k)).2
  have hL_ns : ∀ z ∈ List.ofFn y, z ∈ U.nearstandard G := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hz
    exact hy_ns k
  have hx_ns : (List.ofFn y).sum ∈ U.nearstandard G := U.list_sum_mem_nearstandard hL_ns
  refine ⟨U.st (List.ofFn y).sum, ?_, U.st_mem_monadSet hx_ns⟩
  rw [mem_egyptianPrimeSum_iff, U.st_list_sum hL_ns, List.map_ofFn]
  exact ⟨fun k ↦ U.st (y k), hy_st, rfl⟩

/-- If `E` is nowhere dense and `T` is locally cofinite at `0` in a Hausdorff topological
additive group `G`, then `E + T` is nowhere dense in `G`. -/
theorem lemmaNWD0 {E T : Set G} (hE : IsNowhereDense E)
    (hT_lcf : IsLocallyCofiniteAtZero T) :
    IsNowhereDense (E + T) := by
  classical
  by_contra hnot
  have hinter_ne : (interior (closure (E + T))).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hnot
  have hsub_not : ¬ interior (closure (E + T)) ⊆ closure E := by
    intro hsub
    have hsub_int : interior (closure (E + T)) ⊆ interior (closure E) :=
      interior_maximal hsub isOpen_interior
    rw [hE] at hsub_int
    exact hinter_ne.ne_empty (Set.subset_empty_iff.mp hsub_int)
  obtain ⟨c, hc_int, hc_ncl⟩ := Set.not_subset.mp hsub_not
  let v : Set G := interior (closure (E + T)) \ closure E
  have hv_open : IsOpen v := isOpen_interior.sdiff isClosed_closure
  have hcv : c ∈ v := ⟨hc_int, hc_ncl⟩
  let J := {p : Set G × Set G //
    IsOpen p.1 ∧ c ∈ p.1 ∧ p.1 ⊆ v ∧ IsOpen p.2 ∧ (0 : G) ∈ p.2}
  let A : J → Set G := fun p ↦ p.1.1 ∩ (E + T) ∩ (closure (E + (T \ p.1.2)))ᶜ
  have hA_ne : ∀ p : J, (A p).Nonempty := by
    rintro ⟨⟨u, w⟩, hu_open, hcu, huv, hw_open, h0w⟩
    have hnwd : IsNowhereDense (E + (T \ w)) :=
      isNowhereDense_add_finite hE (hT_lcf.sdiff_finite hw_open h0w)
    have hu_not_sub : ¬ u ⊆ closure (E + (T \ w)) := by
      intro hsub
      have hsub_int : u ⊆ interior (closure (E + (T \ w))) :=
        interior_maximal hsub hu_open
      rw [hnwd] at hsub_int
      exact (Set.nonempty_of_mem hcu).ne_empty (Set.subset_empty_iff.mp hsub_int)
    obtain ⟨y, hyu, hy_ncl⟩ := Set.not_subset.mp hu_not_sub
    have hy_cl_sum : y ∈ closure (E + T) :=
      interior_subset (huv hyu).1
    have hnbhd_open : IsOpen (u \ closure (E + (T \ w))) :=
      hu_open.sdiff isClosed_closure
    obtain ⟨z, hz_mem, hz_sum⟩ :=
      mem_closure_iff.mp hy_cl_sum (u \ closure (E + (T \ w))) hnbhd_open ⟨hyu, hy_ncl⟩
    exact ⟨z, ⟨hz_mem.1, hz_sum⟩, hz_mem.2⟩
  have hFIP : ∀ s : Finset J, (⋂ p ∈ s, A p).Nonempty := by
    intro s
    let u₀ : Set G := v ∩ ⋂ p ∈ s, p.1.1
    let w₀ : Set G := Set.univ ∩ ⋂ p ∈ s, p.1.2
    have hu₀_open : IsOpen u₀ :=
      hv_open.inter (isOpen_biInter_finset fun p _ ↦ p.2.1)
    have hcu₀ : c ∈ u₀ :=
      ⟨hcv, Set.mem_iInter₂.mpr fun p _ ↦ p.2.2.1⟩
    have hu₀v : u₀ ⊆ v := Set.inter_subset_left
    have hw₀_open : IsOpen w₀ :=
      isOpen_univ.inter (isOpen_biInter_finset fun p _ ↦ p.2.2.2.2.1)
    have h0w₀ : (0 : G) ∈ w₀ :=
      ⟨Set.mem_univ 0, Set.mem_iInter₂.mpr fun p _ ↦ p.2.2.2.2.2⟩
    let p₀ : J := ⟨(u₀, w₀), hu₀_open, hcu₀, hu₀v, hw₀_open, h0w₀⟩
    obtain ⟨z, hz⟩ := hA_ne p₀
    refine ⟨z, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    have hz_u : z ∈ p.1.1 := Set.mem_iInter₂.mp hz.1.1.2 p hp
    have hw_sub : w₀ ⊆ p.1.2 :=
      Set.inter_subset_right.trans (Set.biInter_subset_of_mem hp)
    have hT_sub : T \ p.1.2 ⊆ T \ w₀ := Set.sdiff_subset_sdiff_right hw_sub
    have hsum_sub : E + (T \ p.1.2) ⊆ E + (T \ w₀) :=
      Set.add_subset_add Subset.rfl hT_sub
    have hcl_sub : closure (E + (T \ p.1.2)) ⊆ closure (E + (T \ w₀)) :=
      closure_mono hsum_sub
    exact ⟨⟨hz_u, hz.1.2⟩, fun hz_cl ↦ hz.2 (hcl_sub hz_cl)⟩
  let U := Ultrafilter.saturatedUltrafilter G
  have hU := Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter G
  obtain ⟨g, hg⟩ := hU.iInter_starSet_nonempty hFIP
  have hg_sum : g ∈ U.starSet (E + T) := by
    let p₁ : J := ⟨(v, Set.univ), hv_open, hcv, Subset.rfl, isOpen_univ, Set.mem_univ 0⟩
    have hp₁ := Set.mem_iInter.mp hg p₁
    dsimp only [A] at hp₁
    rw [U.starSet_inter, U.starSet_inter] at hp₁
    exact hp₁.1.2
  rw [U.starSet_add] at hg_sum
  obtain ⟨e, heE, t, htT, het⟩ := Set.mem_add.mp hg_sum
  have ht_monad : t ∈ U.monadSet (0 : G) := by
    refine (U.mem_monadSet_iff).mpr fun w hw h0w ↦ ?_
    let pw : J := ⟨(v, w), hv_open, hcv, Subset.rfl, hw, h0w⟩
    have hpw := Set.mem_iInter.mp hg pw
    dsimp only [A] at hpw
    rw [U.starSet_inter, U.starSet_compl] at hpw
    have ht_not_sdiff : t ∉ U.starSet (T \ w) := by
      intro ht_sdiff
      have hgt_mem : g ∈ U.starSet (E + (T \ w)) := by
        rw [← het, U.starSet_add]
        exact Set.add_mem_add heE ht_sdiff
      exact hpw.2 (U.starSet_mono subset_closure hgt_mem)
    rw [U.starSet_sdiff] at ht_not_sdiff
    by_contra htw
    exact ht_not_sdiff ⟨htT, htw⟩
  have hg_monad : g ∈ U.monadSet c := by
    refine (U.mem_monadSet_iff).mpr fun u hu hcu ↦ ?_
    let pu : J := ⟨(u ∩ v, Set.univ), hu.inter hv_open, ⟨hcu, hcv⟩,
      Set.inter_subset_right, isOpen_univ, Set.mem_univ 0⟩
    have hpu := Set.mem_iInter.mp hg pu
    dsimp only [A] at hpu
    rw [U.starSet_inter, U.starSet_inter, U.starSet_inter] at hpu
    exact hpu.1.1.1
  have hg_ns : g ∈ U.nearstandard G := U.mem_nearstandard_of_mem_monadSet hg_monad
  have ht_ns : t ∈ U.nearstandard G := U.mem_nearstandard_of_mem_monadSet ht_monad
  have he_eq : e = g - t := eq_sub_of_add_eq het
  have he_ns : e ∈ U.nearstandard G :=
    he_eq ▸ (U.nearstandardSubgroup G).sub_mem hg_ns ht_ns
  have he_st : U.st e = c := by
    rw [he_eq, U.st_sub hg_ns ht_ns, U.st_of_mem_monadSet hg_monad,
      U.st_of_mem_monadSet ht_monad, sub_zero]
  have he_monad : e ∈ U.monadSet c := he_st ▸ U.st_mem_monadSet he_ns
  exact hc_ncl (U.mem_closure_of_starSet_inter_monadSet_nonempty ⟨e, heE, he_monad⟩)

/-- If `n > 0` and `T_0, …, T_{n-1}` are locally cofinite at `0` and nowhere dense in a
Hausdorff topological additive group `G`, then `E_n = T_0 + ⋯ + T_{n-1}` is nowhere dense
in `G`. -/
theorem thmNWD {n : ℕ} (hn : 0 < n) {T : Fin n → Set G}
    (hT_lcf : ∀ k, IsLocallyCofiniteAtZero (T k))
    (hT_nwd : ∀ k, IsNowhereDense (T k)) :
    IsNowhereDense (egyptianSum T) := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      rw [egyptianSum_one]
      exact hT_nwd 0
    | succ k =>
      rw [egyptianSum_succ]
      exact lemmaNWD0
        (ih (Nat.succ_pos k) (fun j ↦ hT_lcf j.castSucc) (fun j ↦ hT_nwd j.castSucc))
        (hT_lcf (Fin.last (k + 1)))

/-- On `G = ℤ` with the discrete topology and `T_k = {1}`, each `T_k` is locally cofinite
at `0` (so `E'_n` is compact), yet `E_n = {n}` is not nowhere dense in `ℤ`. -/
theorem not_isNowhereDense_egyptianSum_int_singleton (n : ℕ) :
    let T : Fin n → Set ℤ := fun _ ↦ {(1 : ℤ)}
    (∀ k, IsLocallyCofiniteAtZero (T k)) ∧
      egyptianSum T = {(n : ℤ)} ∧
      ¬ IsNowhereDense (egyptianSum T) := by
  intro T
  have hsum_ones : (List.ofFn (fun _ : Fin n ↦ (1 : ℤ))).sum = n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.sum_cons, ih]
      omega
  have heq : egyptianSum T = {(n : ℤ)} := by
    ext z
    simp only [mem_egyptianSum_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_fun : a = fun _ ↦ (1 : ℤ) := funext fun k ↦ ha k
      subst ha_fun
      exact hsum_ones
    · rintro rfl
      exact ⟨fun _ ↦ 1, fun _ ↦ rfl, hsum_ones⟩
  refine ⟨fun _ ↦ isLocallyCofiniteAtZero_of_finite (Set.finite_singleton 1) (by decide),
    heq, ?_⟩
  intro hnwd
  rw [heq] at hnwd
  have hint : ({(n : ℤ)} : Set ℤ) ⊆ interior (closure {(n : ℤ)}) :=
    interior_maximal subset_closure (isOpen_discrete _)
  have hmem : (n : ℤ) ∈ interior (closure {(n : ℤ)}) := hint rfl
  change interior (closure {(n : ℤ)}) = ∅ at hnwd
  rw [hnwd] at hmem
  exact hmem

end CompactnessAndNowhereDense

section ThreeTermFiniteness

private lemma starSet_not_zero_of_lcf {I : Type v} {U : Ultrafilter I} {G : Type u}
    [Zero G] [TopologicalSpace G] {T : Set G} (hT : IsLocallyCofiniteAtZero T) :
    (0 : Germ (U : Filter I) G) ∉ U.starSet T := by
  intro h0
  exact hT.zero_notMem ((U.const_mem_starSet).mp h0)

/-- Let `T_0, T_1, T_2 ⊆ G` be locally cofinite at `0` in a Hausdorff topological additive
group `G` and let `g : G` (in particular `g ∈ E_3`). Then either `g` has finitely many
representations in `E_3`, or `g ∈ T_0 ∪ T_1 ∪ T_2`, or `g = 0`. -/
theorem thmE3finite {G : Type u} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {T : Fin 3 → Set G}
    (hT : ∀ k, IsLocallyCofiniteAtZero (T k)) (g : G) :
    (egyptianReps T g).Finite ∨ g ∈ T 0 ∪ T 1 ∪ T 2 ∨ g = 0 := by
  classical
  by_cases hfin : (egyptianReps T g).Finite
  · exact Or.inl hfin
  · right
    by_cases hg0 : g = 0
    · exact Or.inr hg0
    · left
      let I := Ultrafilter.SaturatedIndex G
      let U : Ultrafilter I := Ultrafilter.saturatedUltrafilter G
      have hU : U.IsSaturatedUltrapower G :=
        Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter G
      obtain ⟨x, hx_star, hx_not_img⟩ :=
        hU.exists_mem_starTupleSet_notMem_image_of_infinite hfin
      rw [egyptianReps_def, U.starTupleSet_ofFn_sum_eq] at hx_star
      obtain ⟨hxT, hx_sum⟩ := hx_star
      have hx_sum' : x 0 + x 1 + x 2 = (g : Germ (U : Filter I) G) := by
        simpa [List.ofFn_succ, add_assoc] using hx_sum
      have hx_ns : ∀ k, x k ∈ U.nearstandard G := fun k ↦ by
        rcases propSTD0 (hT k) (hxT k) with ⟨a, _, ha⟩ | hclose
        · exact ha ▸ U.const_mem_nearstandard a
        · exact U.mem_nearstandard_of_mem_monadSet
            ((U.infinitesimallyClose_zero_iff_mem_monadSet_zero).mp hclose)
      have hst_sum : U.st (x 0) + U.st (x 1) + U.st (x 2) = g := by
        have h12 : x 0 + x 1 ∈ U.nearstandard G :=
          (U.nearstandardSubgroup G).add_mem (hx_ns 0) (hx_ns 1)
        have h_st := congrArg U.st hx_sum'
        rw [U.st_add h12 (hx_ns 2), U.st_add (hx_ns 0) (hx_ns 1), U.st_const] at h_st
        exact h_st
      have hstd_or_zero : ∀ k, (∃ a ∈ T k, x k = (a : Germ (U : Filter I) G)) ∨
          (x k ∈ U.monadSet (0 : G) ∧ U.st (x k) = 0) := fun k ↦ by
        rcases propSTD0 (hT k) (hxT k) with ⟨a, haT, ha_eq⟩ | hclose
        · exact Or.inl ⟨a, haT, ha_eq.symm⟩
        · have hm : x k ∈ U.monadSet (0 : G) :=
            (U.infinitesimallyClose_zero_iff_mem_monadSet_zero).mp hclose
          exact Or.inr ⟨hm, U.st_of_mem_monadSet hm⟩
      have hcontra_all : ¬ ((∃ a ∈ T 0, x 0 = (a : Germ (U : Filter I) G)) ∧
          (∃ b ∈ T 1, x 1 = (b : Germ (U : Filter I) G)) ∧
          (∃ c ∈ T 2, x 2 = (c : Germ (U : Filter I) G))) := by
        rintro ⟨⟨a, haT, hx0⟩, ⟨b, hbT, hx1⟩, ⟨c, hcT, hx2⟩⟩
        let rep : Fin 3 → G := ![a, b, c]
        have hrep_mem : ∀ k, rep k ∈ T k := by
          rintro ⟨k, hk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk2 | rfl
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk1 | rfl
            · have hk0 : k = 0 := by omega
              subst hk0; exact haT
            · exact hbT
          · exact hcT
        have hrep_sum : (List.ofFn rep).sum = g := by
          apply Germ.const_injective (l := (U : Filter I))
          dsimp only
          rw [← hx_sum']
          simp [rep, List.ofFn_succ, hx0, hx1, hx2, add_assoc]
          rfl
        apply hx_not_img
        refine ⟨rep, mem_egyptianReps_iff.mpr ⟨hrep_mem, hrep_sum⟩, ?_⟩
        ext ⟨k, hk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk2 | rfl
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hk1 | rfl
          · have hk0 : k = 0 := by omega
            subst hk0; simp [rep, hx0]
          · simp [rep, hx1]
        · simp [rep, hx2]
      have hcontra_single : ∀ (k : Fin 3) (c : G),
          x k = (c : Germ (U : Filter I) G) → x k ∈ U.monadSet (0 : G) → False := by
        intro k c hxc hxm
        have hc0 : c = 0 := by
          rw [← U.st_const c, ← hxc, U.st_of_mem_monadSet hxm]
        rw [hc0] at hxc
        exact starSet_not_zero_of_lcf (hT k) (hxc ▸ hxT k)
      rcases hstd_or_zero 0 with ⟨a, haT, hx0⟩ | ⟨hm0, hst0⟩
      · rcases hstd_or_zero 1 with ⟨b, hbT, hx1⟩ | ⟨hm1, hst1⟩
        · rcases hstd_or_zero 2 with ⟨c, hcT, hx2⟩ | ⟨hm2, _⟩
          · exact False.elim (hcontra_all ⟨⟨a, haT, hx0⟩, ⟨b, hbT, hx1⟩, ⟨c, hcT, hx2⟩⟩)
          · have hx2_eq : x 2 = ((-(a + b) + g : G) : Germ (U : Filter I) G) := by
              have h := hx_sum'
              rw [hx0, hx1] at h
              calc x 2 = -((a : Germ (U : Filter I) G) + b) +
                      ((a : Germ (U : Filter I) G) + b + x 2) := by
                      rw [neg_add_cancel_left]
                _ = ((-(a + b) + g : G) : Germ (U : Filter I) G) := by
                      rw [h]; rfl
            exact False.elim (hcontra_single 2 (-(a + b) + g) hx2_eq hm2)
        · rcases hstd_or_zero 2 with ⟨c, hcT, hx2⟩ | ⟨_, hst2⟩
          · have hx1_eq : x 1 = ((-a + g - c : G) : Germ (U : Filter I) G) := by
              have h := hx_sum'
              rw [hx0, hx2] at h
              calc x 1 = -(a : Germ (U : Filter I) G) + ((a : Germ (U : Filter I) G) + x 1) :=
                      (neg_add_cancel_left _ _).symm
                _ = (-(a : Germ (U : Filter I) G) + ((a : Germ (U : Filter I) G) + x 1)) +
                      (c : Germ (U : Filter I) G) - c := (add_sub_cancel_right _ _).symm
                _ = -(a : Germ (U : Filter I) G) +
                      ((a : Germ (U : Filter I) G) + x 1 + c) - c := by
                      rw [add_assoc (-(a : Germ (U : Filter I) G))]
                _ = ((-a + g - c : G) : Germ (U : Filter I) G) := by
                      rw [h]; rfl
            exact False.elim (hcontra_single 1 (-a + g - c) hx1_eq hm1)
          · have hga : g = a := by
              rw [← hst_sum, hx0, U.st_const, hst1, hst2, add_zero, add_zero]
            exact Or.inl (Or.inl (hga ▸ haT))
      · rcases hstd_or_zero 1 with ⟨b, hbT, hx1⟩ | ⟨_, hst1⟩
        · rcases hstd_or_zero 2 with ⟨c, hcT, hx2⟩ | ⟨_, hst2⟩
          · have hx0_eq : x 0 = ((g - (b + c) : G) : Germ (U : Filter I) G) := by
              have h := hx_sum'
              rw [hx1, hx2, add_assoc] at h
              calc x 0 = (x 0 + ((b : Germ (U : Filter I) G) + c)) -
                      ((b : Germ (U : Filter I) G) + c) := by
                      rw [add_sub_cancel_right]
                _ = ((g - (b + c) : G) : Germ (U : Filter I) G) := by
                      rw [h]; rfl
            exact False.elim (hcontra_single 0 (g - (b + c)) hx0_eq hm0)
          · have hgb : g = b := by
              rw [← hst_sum, hst0, hx1, U.st_const, hst2, zero_add, add_zero]
            exact Or.inl (Or.inr (hgb ▸ hbT))
        · rcases hstd_or_zero 2 with ⟨c, hcT, hx2⟩ | ⟨_, hst2⟩
          · have hgc : g = c := by
              rw [← hst_sum, hst0, hst1, hx2, U.st_const, zero_add, zero_add]
            exact Or.inr (hgc ▸ hcT)
          · exfalso
            apply hg0
            rw [← hst_sum, hst0, hst1, hst2, add_zero, add_zero]

end ThreeTermFiniteness

end Papers.arxiv_2410_24165
