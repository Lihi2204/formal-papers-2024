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
public import Papers.arxiv_2410_24165.Defs
public import Papers.arxiv_2410_24165.TopologicalResults

/-!
# Ordered Topological Group Results on Generalized Egyptian Fractions

This module formalizes the ordered-group theorems from Sections 2 and 4 of David A. Ross,
"Egyptian fractions on groups" (`arXiv:2410.24165`), on potentially non-abelian partially
ordered Hausdorff topological groups.

## Main declarations

- `propSTDless`: for LCF0 subsets `T_k` of the positive cone, `st(x) ≤ x` for all
  `x = x_0 + ⋯ + x_{n-1} ∈ *E_n`, and `st(x) < x` if some `x_i` is nonstandard.
- `thmFinite`: every element `g : G` (in particular every `g ∈ E_n`) has only finitely
  many representations in `E_n` when each `T_k` is an LCF0 subset of the positive cone.
- `thmDecrease`: when the order respects the topology, every infinite subset `S ⊆ E_n`
  contains a strictly decreasing sequence.
- `corNoStrictlyIncreasing`: under the same hypotheses, `E_n` contains no strictly
  increasing sequence.

## Source correspondence

- `main.tex` (`arXiv:2410.24165`), Sections 2 and 4:
  - Proposition `\label{STDless}` (`main.tex:315-326`): `propSTDless`.
  - Theorem `\label{Finite}` (`main.tex:167-168, 328-330`): `thmFinite`.
  - Theorem `\label{Decrease}` (`main.tex:174-176, 347-354`): `thmDecrease`.
  - Corollary (`main.tex:180-182`): `corNoStrictlyIncreasing`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2410_24165

open Filter Set Topology Ultrafilter

universe u v

section OrderedStandardPart

private lemma list_sum_le_ofFn {α : Type*} [AddMonoid α] [Preorder α]
    [AddLeftMono α] [AddRightMono α] {n : ℕ} {f g : Fin n → α}
    (hle : ∀ k, f k ≤ g k) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons]
    exact add_le_add (hle 0) (ih fun k ↦ hle k.succ)

private lemma list_sum_lt_ofFn_exists {α : Type*} [AddMonoid α] [PartialOrder α]
    [AddLeftMono α] [AddRightMono α] [AddLeftStrictMono α] [AddRightStrictMono α]
    {n : ℕ} {f g : Fin n → α} (hle : ∀ k, f k ≤ g k) (hlt : ∃ i, f i < g i) :
    (List.ofFn f).sum < (List.ofFn g).sum := by
  induction n with
  | zero => exact False.elim (Fin.elim0 hlt.choose)
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons]
    obtain ⟨i, hi⟩ := hlt
    refine Fin.cases ?_ ?_ i hi
    · intro h0
      exact add_lt_add_of_lt_of_le h0 (list_sum_le_ofFn fun j ↦ hle j.succ)
    · intro j hj
      exact add_lt_add_of_le_of_lt (hle 0) (ih (fun k ↦ hle k.succ) ⟨j, hj⟩)

private lemma coe_list_sum_const {I : Type v} {U : Ultrafilter I} {G : Type u} [AddMonoid G]
    {n : ℕ} (a : Fin n → G) :
    ((List.ofFn a).sum : Germ (U : Filter I) G) =
      (List.ofFn fun k ↦ (a k : Germ (U : Filter I) G)).sum :=
  (Germ.coe_list_sum (l := (U : Filter I)) (fun k (_ : I) ↦ a k)).symm

variable {I : Type v} {U : Ultrafilter I} {G : Type u}
variable [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
variable [PartialOrder G] [AddLeftMono G] [AddRightMono G]

/-- Let `T_0, …, T_{n-1}` be LCF0 subsets of the positive cone of an ordered Hausdorff
topological group `G`, and let `x_k ∈ *T_k`. Then:
(i) `x = x_0 + ⋯ + x_{n-1}` is nearstandard and `st(x) ≤ x`;
(ii) if in addition some `x_i` is not in the standard image of `T_i`, then `st(x) < x`. -/
theorem propSTDless {n : ℕ} {T : Fin n → Set G}
    (hT_lcf : ∀ k, IsLocallyCofiniteAtZero (T k))
    (hT_pos : ∀ k, T k ⊆ positiveCone G)
    {x : Fin n → Germ (U : Filter I) G} (hx : ∀ k, x k ∈ U.starSet (T k)) :
    ((List.ofFn x).sum ∈ U.nearstandard G ∧
        ((U.st (List.ofFn x).sum : G) : Germ (U : Filter I) G) ≤ (List.ofFn x).sum) ∧
      ((∃ i : Fin n, x i ∉ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T i) →
        ((U.st (List.ofFn x).sum : G) : Germ (U : Filter I) G) < (List.ofFn x).sum) := by
  have hx_pos : ∀ k, (0 : Germ (U : Filter I) G) < x k := by
    intro k
    have hsub := U.starSet_mono (hT_pos k) (hx k)
    rw [positiveCone_def, U.starSet_setOf_pos] at hsub
    exact hsub
  have hx_ns : ∀ k, x k ∈ U.nearstandard G := fun k ↦ by
    rcases propSTD0 (hT_lcf k) (hx k) with ⟨g, _, hg⟩ | hclose
    · exact hg ▸ U.const_mem_nearstandard g
    · exact U.mem_nearstandard_of_mem_monadSet
        ((U.infinitesimallyClose_zero_iff_mem_monadSet_zero).mp hclose)
  have hx_le : ∀ k, ((U.st (x k) : G) : Germ (U : Filter I) G) ≤ x k := by
    intro k
    by_cases hmem : x k ∈ (fun g : G ↦ (g : Germ (U : Filter I) G)) '' T k
    · rcases hmem with ⟨g, _, hg_eq⟩
      rw [← hg_eq, U.st_const]
    · have hm : x k ∈ U.monadSet (0 : G) :=
        mem_monadSet_zero_of_starSet_notMem_image (hT_lcf k) (hx k) hmem
      rw [U.st_of_mem_monadSet hm]
      exact (hx_pos k).le
  have hL_ns : ∀ z ∈ List.ofFn x, z ∈ U.nearstandard G := by
    intro z hz
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hz
    exact hx_ns k
  have hsum_ns : (List.ofFn x).sum ∈ U.nearstandard G :=
    U.list_sum_mem_nearstandard hL_ns
  have hst_eq : ((U.st (List.ofFn x).sum : G) : Germ (U : Filter I) G) =
      (List.ofFn (fun k ↦ ((U.st (x k) : G) : Germ (U : Filter I) G))).sum := by
    rw [U.st_list_sum hL_ns, List.map_ofFn]
    exact coe_list_sum_const (fun k ↦ U.st (x k))
  refine ⟨⟨hsum_ns, ?_⟩, ?_⟩
  · rw [hst_eq]
    exact list_sum_le_ofFn hx_le
  · rintro ⟨i, hi_not⟩
    rw [hst_eq]
    refine list_sum_lt_ofFn_exists hx_le ⟨i, ?_⟩
    have hm : x i ∈ U.monadSet (0 : G) :=
      mem_monadSet_zero_of_starSet_notMem_image (hT_lcf i) (hx i) hi_not
    rw [U.st_of_mem_monadSet hm]
    exact hx_pos i

end OrderedStandardPart

section OrderedMainTheorems

variable {G : Type u} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
variable [PartialOrder G] [AddLeftMono G] [AddRightMono G]

/-- In an ordered Hausdorff topological group `G`, if `T_0, …, T_{n-1}` are LCF0 subsets of the
positive cone, then every `g : G` (in particular every `g ∈ E_n`) has only finitely many
representations in `E_n`. -/
theorem thmFinite {n : ℕ} {T : Fin n → Set G}
    (hT_lcf : ∀ k, IsLocallyCofiniteAtZero (T k))
    (hT_pos : ∀ k, T k ⊆ positiveCone G) (g : G) :
    (egyptianReps T g).Finite := by
  by_contra hinf
  let I := Ultrafilter.SaturatedIndex G
  let U : Ultrafilter I := Ultrafilter.saturatedUltrafilter G
  have hU : U.IsSaturatedUltrapower G :=
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter G
  obtain ⟨x, hx_star, hx_not_img⟩ :=
    hU.exists_mem_starTupleSet_notMem_image_of_infinite hinf
  rw [egyptianReps_def, U.starTupleSet_ofFn_sum_eq] at hx_star
  obtain ⟨hxT, hx_sum⟩ := hx_star
  have hx_nonstd : ∃ i : Fin n,
      x i ∉ (fun a : G ↦ (a : Germ (U : Filter I) G)) '' T i := by
    by_contra hall
    push Not at hall
    choose a haT ha_eq using hall
    have hvec : x = fun k ↦ (a k : Germ (U : Filter I) G) := funext fun k ↦ (ha_eq k).symm
    have ha_sum : (List.ofFn a).sum = g := by
      apply Germ.const_injective (l := (U : Filter I))
      dsimp only
      rw [← hx_sum, hvec, coe_list_sum_const]
    apply hx_not_img
    exact ⟨a, mem_egyptianReps_iff.mpr ⟨haT, ha_sum⟩, hvec.symm⟩
  have hlt := (propSTDless hT_lcf hT_pos hxT).2 hx_nonstd
  rw [hx_sum, U.st_const] at hlt
  exact lt_irrefl _ hlt

/-- In an ordered Hausdorff topological group `G` where the order respects the topology, if
`T_0, …, T_{n-1}` are LCF0 subsets of the positive cone, then every infinite subset `S ⊆ E_n`
contains a strictly decreasing sequence. -/
theorem thmDecrease (hord : OrderRespectsTopology G) {n : ℕ} {T : Fin n → Set G}
    (hT_lcf : ∀ k, IsLocallyCofiniteAtZero (T k))
    (hT_pos : ∀ k, T k ⊆ positiveCone G)
    {S : Set G} (hS_sub : S ⊆ egyptianSum T) (hS_inf : S.Infinite) :
    ∃ g : ℕ → G, (∀ m, g m ∈ S) ∧ StrictAnti g := by
  classical
  let I := Ultrafilter.SaturatedIndex G
  let U : Ultrafilter I := Ultrafilter.saturatedUltrafilter G
  have hU : U.IsSaturatedUltrapower G :=
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter G
  obtain ⟨s, hsS, hs_not_img⟩ := hU.exists_mem_starSet_notMem_image_of_infinite hS_inf
  have hs_sum : s ∈ U.starSet (egyptianSum T) := U.starSet_mono hS_sub hsS
  rw [egyptianSum_def, U.starSet_ofFn_sum] at hs_sum
  obtain ⟨x, hxT, hx_sum⟩ := hs_sum
  have hx_nonstd : ∃ i : Fin n,
      x i ∉ (fun a : G ↦ (a : Germ (U : Filter I) G)) '' T i := by
    by_contra hall
    push Not at hall
    choose a haT ha_eq using hall
    have hvec : x = fun k ↦ (a k : Germ (U : Filter I) G) := funext fun k ↦ (ha_eq k).symm
    have hsum_eq : ((List.ofFn a).sum : Germ (U : Filter I) G) = s := by
      rw [← hx_sum, hvec, coe_list_sum_const]
    have ha_mem : (List.ofFn a).sum ∈ S := by
      rw [← U.const_mem_starSet (A := S)]
      exact hsum_eq ▸ hsS
    exact hs_not_img ⟨(List.ofFn a).sum, ha_mem, hsum_eq⟩
  have hstd := propSTDless hT_lcf hT_pos hxT
  rw [hx_sum] at hstd
  obtain ⟨⟨hs_ns, _⟩, hst_lt⟩ := hstd
  have hs_lt : ((U.st s : G) : Germ (U : Filter I) G) < s := hst_lt hx_nonstd
  let g : G := U.st s
  have hs_monad : s ∈ U.monadSet g := U.st_mem_monadSet hs_ns
  have hA1_ne : {x : G | x ∈ S ∧ g < x}.Nonempty := by
    rw [← U.starSet_nonempty_iff]
    refine ⟨s, ?_⟩
    have hset : {x : G | x ∈ S ∧ g < x} = S ∩ Set.Ioi g := rfl
    rw [hset, U.starSet_inter, U.starSet_Ioi]
    exact ⟨hsS, hs_lt⟩
  let StepType := {y : G // y ∈ S ∧ g < y}
  have hbase : StepType := ⟨hA1_ne.choose, hA1_ne.choose_spec⟩
  have hnext : ∀ y : StepType, ∃ z : StepType, z.1 < y.1 := by
    intro ⟨y, _, hgy⟩
    let A := {x : G | x ∈ S ∧ g < x} ∩ {x : G | x < y}
    have hs_in_ray : s ∈ U.starSet {x : G | x < y} :=
      (U.mem_monadSet_iff).mp hs_monad {x : G | x < y}
        ((orderRespectsTopology_iff G).mp hord y) hgy
    have hA_ne : A.Nonempty := by
      rw [← U.starSet_nonempty_iff]
      refine ⟨s, ?_⟩
      rw [U.starSet_inter]
      refine ⟨?_, hs_in_ray⟩
      have hset : {x : G | x ∈ S ∧ g < x} = S ∩ Set.Ioi g := rfl
      rw [hset, U.starSet_inter, U.starSet_Ioi]
      exact ⟨hsS, hs_lt⟩
    obtain ⟨z, ⟨hzS, hgz⟩, hzy⟩ := hA_ne
    exact ⟨⟨z, hzS, hgz⟩, hzy⟩
  let seq : ℕ → StepType := Nat.rec hbase fun _ prev ↦ (hnext prev).choose
  have hseq_step : ∀ m, (seq (m + 1)).1 < (seq m).1 :=
    fun m ↦ (hnext (seq m)).choose_spec
  exact ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2.1, strictAnti_nat_of_succ_lt hseq_step⟩

/-- In an ordered Hausdorff topological group `G` where the order respects the topology, if
`T_0, …, T_{n-1}` are LCF0 subsets of the positive cone, then there is no strictly increasing
sequence in `E_n`. -/
theorem corNoStrictlyIncreasing (hord : OrderRespectsTopology G) {n : ℕ}
    {T : Fin n → Set G} (hT_lcf : ∀ k, IsLocallyCofiniteAtZero (T k))
    (hT_pos : ∀ k, T k ⊆ positiveCone G) :
    ¬ ∃ f : ℕ → G, (∀ m, f m ∈ egyptianSum T) ∧ StrictMono f := by
  rintro ⟨f, hf_mem, hf_mono⟩
  have hS_sub : Set.range f ⊆ egyptianSum T := Set.range_subset_iff.mpr hf_mem
  have hS_inf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_mono.injective
  obtain ⟨g, hg_mem, hg_anti⟩ := thmDecrease hord hT_lcf hT_pos hS_sub hS_inf
  choose idx hidx using fun m ↦ hg_mem m
  have hidx_anti : StrictAnti idx := fun a b hab ↦
    hf_mono.lt_iff_lt.mp (by rw [hidx a, hidx b]; exact hg_anti hab)
  have hle : ∀ m : ℕ, idx m ≤ idx 0 - m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hlt : idx (k + 1) < idx k := hidx_anti (Nat.lt_succ_self k)
      omega
  have hlt0 : idx (idx 0 + 1) < idx (idx 0) :=
    hidx_anti (Nat.lt_succ_self (idx 0))
  have hle0 := hle (idx 0)
  omega

end OrderedMainTheorems

end Papers.arxiv_2410_24165
