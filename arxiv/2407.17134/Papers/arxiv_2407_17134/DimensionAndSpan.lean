module

public import PaperLib.LinearAlgebra.NearVectorSpace.Dimension
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Papers.arxiv_2407_17134.Additions
public import Papers.arxiv_2407_17134.DistributiveModule
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Boonzaaier, Sophie Marques,
   Daniella Moore, "Distributive decomposition of near-vector spaces", arXiv:2407.17134,
   https://arxiv.org/abs/2407.17134, DOI: https://doi.org/10.1142/s021949882650088x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Dimension of Regular Near-Vector Spaces, Two-Level Decomposition, and Span of an Element

Formalization of Corollary 4.5, Remark 4.6(2), and Lemma 4.7
(`\label{dimension}`–`\label{spanfamily}`) of *Distributive decomposition of near-vector spaces*
(`arXiv:2407.17134v1`) inside `Papers.«arxiv-2407.17134»` under standard Lean axioms:

1. **Corollary 4.5 (`\label{dimension}`)**: for any regular left near-vector space `V` over `F`
   and any `u ∈ Q(V)*`, `nearDim F V = Module.rank (F_u)_d (Q_u(V)) = nearDim (F_u)_d (Q_u(V))`
   (`corollary_4_5`).
2. **Remark 4.6(2) (`\label{rem}`)**: every (not necessarily regular) left near-vector space `V`
   decomposes into maximal regular subspaces `W i` (`exists_isRegularDecompFamily`), each of which
   further decomposes via Theorem 4.3 `(8)` into distributive subspaces `Q_{δ_{i,j} u_i}(W i)`
   (`remark_4_6_2_twoLevel`), yielding a combined internal direct sum decomposition of `V` into
   distributive additive subgroups indexed by `(i, j)` (`remark_4_6_2_directSum`).
3. **Lemma 4.7 (`\label{spanfamily}`, sharp repair & nonzero specialization)**: for any regular
   decomposition family `W : ι → NearSubspace F V`, vector `v : V`, and regular components
   `c : ι → V`, every `c i ∈ NearSubspace.span F {v}`, the nonzero-component restriction
   `i ↦ NearSubspace.span F {⟨c i.1, _⟩}` over `{i : ι // c i ≠ 0}` is a regular decomposition
   family of `NearSubspace.span F {v}`, and
   `elemDim F v = ∑ᶠ i, elemDim F (c i) ≥ |{i ∈ ι | c i ≠ 0}| = |{c i | c i ≠ 0}|`
   (`lemma_4_7`, plus `lemma_4_7_of_ne_zero` when `∀ i, c i ≠ 0`).
-/

public section

namespace Papers.arxiv_2407_17134

open NearVectorSpace LeftNearField
open scoped NearVectorSpace.Decomposition Cardinal

/-! ### 1. Corollary 4.5: Dimension equality for regular near-vector spaces -/

section Corollary45

universe u v

/-- **Corollary 4.5** (`\label{dimension}`): if `V` is a regular left near-vector space over `F`
and `u ∈ Q(V)*`, then `nearDim F V` equals the dimension of `Q_u(V)` as a vector space over the
distributive division subring `(F_u)_d`. -/
theorem corollary_4_5 {F : Type u} {V : Type v} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (hreg : IsRegular F V) {u : V} (hu : u ∈ quasiKernel F V)
    (hu0 : u ≠ 0) :
    let D := DistributiveSubring (InducedNearField F u hu hu0)
    nearDim F V = Module.rank D (quasiKernelAt F u hu hu0) ∧
      (let _ := NearVectorSpace.ofModule (D := D) (V := ↥(quasiKernelAt F u hu hu0))
      nearDim F V = nearDim D (quasiKernelAt F u hu hu0)) := by
  intro D
  let _ : Nontrivial V := ⟨⟨u, 0, hu0⟩⟩
  have h8 : Thm43Cond8 F V :=
    (thm43_cond1_iff_cond7.trans thm43_cond7_iff_cond8).mp ((thm43Cond1_iff F V).mpr hreg)
  let b := Module.Basis.ofVectorSpace D (quasiKernelAt F u hu hu0)
  have hsb : IsScalarBasis F (fun k ↦ ((b k : quasiKernelAt F u hu hu0) : V)) :=
    thm43_cond8_implies_cond9_univ h8 hu hu0 b
  have hrank : nearDim F V = Module.rank D (quasiKernelAt F u hu hu0) :=
    hsb.mk_eq_nearDim.symm.trans b.mk_eq_rank''
  refine ⟨hrank, ?_⟩
  dsimp only
  let _ := NearVectorSpace.ofModule (D := D) (V := ↥(quasiKernelAt F u hu hu0))
  exact hrank.trans (nearDim_eq_rank_of_divisionRing D (quasiKernelAt F u hu hu0)).symm

end Corollary45

/-! ### 2. Remark 4.6(2): Combined regular and distributive decomposition -/

section Remark46Two

universe u v

private theorem nontrivial_of_ne_bot {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] {W : NearSubspace F V} (hW : W ≠ ⊥) : Nontrivial W := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hW (le_bot_iff.mp fun x hx ↦
    NearSubspace.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)))

private theorem coe_finset_sum_subspace {F V κ : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] (W : NearSubspace F V) (s : Finset κ) (g : κ → W) :
    ((∑ i ∈ s, g i : W) : V) = ∑ i ∈ s, (g i : V) := by
  rw [← W.subtypeHom_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ W.subtypeHom_apply _

/-- **Remark 4.6(2)** (`\label{rem}`, two-level form): every left near-vector space `V` admits a
regular decomposition family `W : ι → NearSubspace F V` (via `exists_isRegularDecompFamily`), and
every maximal regular summand `W i` is nontrivial and decomposes by Theorem 4.3 `(1) → (8)` into an
internal direct sum of distributive vector spaces `Q_{δ_{i,j} u_i}(W i)`. -/
theorem remark_4_6_2_twoLevel (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (W : ι → NearSubspace F V),
      IsRegularDecompFamily F W ∧ ∀ i : ι, Nontrivial (W i) ∧ Thm43Cond8 F (W i) := by
  obtain ⟨ι, hdec, W, hW⟩ := exists_isRegularDecompFamily F V
  have hW' := (isRegularDecompFamily_def F W).mp hW
  refine ⟨ι, hdec, W, hW, fun i ↦ ?_⟩
  have hWi := (isMaximalRegular_def F (W i)).mp (hW'.1 i)
  let _ : Nontrivial (W i) := nontrivial_of_ne_bot hWi.1
  exact ⟨inferInstance,
    (thm43_cond1_iff_cond7.trans thm43_cond7_iff_cond8).mp ((thm43Cond1_iff F (W i)).mpr hWi.2.1)⟩

private theorem twoLevel_directSum_internal {F : Type u} {V : Type v} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] {ι : Type v} [DecidableEq ι]
    (W : ι → NearSubspace F V)
    (hW : IsRegularDecompFamily F W)
    (u : ∀ i, W i) (hu : ∀ i, u i ∈ quasiKernel F (W i)) (hu0 : ∀ i, u i ≠ 0)
    (J : ι → Type u) [∀ i, DecidableEq (J i)]
    (b : ∀ i, Module.Basis (J i)
      (DistributiveSubring (InducedNearField F (u i) (hu i) (hu0 i)))ᵐᵒᵖ
      (InducedNearField F (u i) (hu i) (hu0 i)))
    (hInt : ∀ i : ι, DirectSum.IsInternal (fun j : J i ↦
      quasiKernelAt F ((b i j).val • u i) (smul_mem_quasiKernel (hu i) (b i j).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ (b i).ne_zero j (InducedNearField.ext h))
          (hu0 i)))) :
    DirectSum.IsInternal (fun p : Σ i : ι, J i ↦
      (quasiKernelAt F ((b p.1 p.2).val • u p.1) (smul_mem_quasiKernel (hu p.1) (b p.1 p.2).val)
        (NearVectorSpace.smul_ne_zero
          (fun h ↦ (b p.1).ne_zero p.2 (InducedNearField.ext h)) (hu0 p.1))).map
        (W p.1).toAddSubgroup.subtype) := by
  classical
  have hW' := (isRegularDecompFamily_def F W).mp hW
  let Q : (p : Σ i : ι, J i) → AddSubgroup (W p.1) := fun p ↦
    quasiKernelAt F ((b p.1 p.2).val • u p.1) (smul_mem_quasiKernel (hu p.1) (b p.1 p.2).val)
      (NearVectorSpace.smul_ne_zero (fun h ↦ (b p.1).ne_zero p.2 (InducedNearField.ext h))
        (hu0 p.1))
  let S : (Σ i : ι, J i) → AddSubgroup V := fun p ↦ (Q p).map (W p.1).toAddSubgroup.subtype
  refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero] at hxy ⊢
    let z := x - y
    have hz0 : DirectSum.coeAddMonoidHom S z = 0 := by rw [map_sub, hxy]
    have hz_mem : ∀ p : Σ i, J i, (z p : V) ∈ W p.1 := fun p ↦ by
      obtain ⟨w, _, hw⟩ := AddSubgroup.mem_map.mp (z p).2
      exact hw ▸ w.2
    let zW : DirectSum ι (fun i ↦ ↥(W i)) :=
      ∑ i ∈ z.support.image Sigma.fst, DirectSum.of (fun k ↦ ↥(W k)) i
        ⟨∑ p ∈ z.support.filter (fun p ↦ p.1 = i), (z p : V),
          sum_mem fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ hz_mem p⟩
    have hzW_coe : DirectSum.coeAddMonoidHom W zW = DirectSum.coeAddMonoidHom S z := by
      rw [map_sum]
      calc ∑ i ∈ z.support.image Sigma.fst,
              DirectSum.coeAddMonoidHom W (DirectSum.of (fun k ↦ ↥(W k)) i
                ⟨∑ p ∈ z.support.filter (fun p ↦ p.1 = i), (z p : V), _⟩)
          = ∑ i ∈ z.support.image Sigma.fst,
              ∑ p ∈ z.support.filter (fun p ↦ p.1 = i), (z p : V) :=
            Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
        _ = ∑ p ∈ z.support, (z p : V) :=
            Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp) _
        _ = DirectSum.coeAddMonoidHom S z := by
            simp [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    have hzW0 : zW = 0 := hW'.2.1 ((hzW_coe.trans hz0).trans (map_zero _).symm)
    refine DFinsupp.ext fun p₀ ↦ ?_
    by_cases hp₀ : p₀ ∈ z.support
    · have hi₀ : p₀.1 ∈ z.support.image Sigma.fst := Finset.mem_image_of_mem _ hp₀
      have hzWi : (zW p₀.1 : V) = 0 := congrArg Subtype.val
        (congrArg (fun d : DirectSum ι (fun k ↦ ↥(W k)) ↦ d p₀.1) hzW0)
      have hzW_eval : (zW p₀.1 : V) = ∑ p ∈ z.support.filter (fun p ↦ p.1 = p₀.1), (z p : V) := by
        dsimp only [zW]
        rw [DirectSum.sum_apply, coe_finset_sum_subspace]
        rw [Finset.sum_eq_single p₀.1 (fun i _ hne ↦ by
            simp [DirectSum.of_eq_of_ne _ _ _ hne.symm]) (fun h ↦ absurd hi₀ h)]
        simp [DirectSum.of_eq_same]
      let Qp₀ : J p₀.1 → AddSubgroup (W p₀.1) := fun j ↦ Q ⟨p₀.1, j⟩
      let zJ : DirectSum (J p₀.1) (fun j ↦ ↥(Qp₀ j)) :=
        ∑ p ∈ z.support.filter (fun p ↦ p.1 = p₀.1),
          if hp : p.1 = p₀.1 then
            DirectSum.of (fun j ↦ ↥(Qp₀ j)) (hp ▸ p.2)
              ⟨⟨(z p : V), hp ▸ hz_mem p⟩, by
                rcases p with ⟨i', j'⟩; dsimp only at hp; subst hp
                obtain ⟨w, hwQ, hweq⟩ := AddSubgroup.mem_map.mp (z ⟨_, j'⟩).2
                exact (Subtype.ext hweq : w = ⟨(z ⟨_, j'⟩ : V), hz_mem ⟨_, j'⟩⟩) ▸ hwQ⟩
          else 0
      have hzJ_coe : (DirectSum.coeAddMonoidHom Qp₀ zJ : W p₀.1) = 0 := by
        apply Subtype.ext; rw [ZeroMemClass.coe_zero, ← hzWi, hzW_eval]
        dsimp only [zJ]; rw [map_sum, coe_finset_sum_subspace]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpeq : p.1 = p₀.1 := (Finset.mem_filter.mp hp).2
        simp only [hpeq, ↓reduceDIte, DirectSum.coeAddMonoidHom_of]
      have hzJ0 : zJ = 0 := (hInt p₀.1).1 hzJ_coe
      have hzJ_eval : (zJ p₀.2 : W p₀.1) = ⟨(z p₀ : V), hz_mem p₀⟩ := by
        dsimp only [zJ]; rw [DirectSum.sum_apply, Finset.sum_eq_single p₀]
        · simp only [↓reduceDIte, DirectSum.of_eq_same]
        · intro p hp hne
          rcases p with ⟨i', j'⟩
          have hi' : i' = p₀.1 := (Finset.mem_filter.mp hp).2
          subst hi'
          have hj' : j' ≠ p₀.2 := fun heq ↦ hne (by rw [heq])
          simp [DirectSum.of_eq_of_ne (β := fun j ↦ ↥(Qp₀ j)) j' p₀.2 _ hj'.symm]
        · intro h
          rw [Finset.mem_filter] at h; exact False.elim (h ⟨hp₀, rfl⟩)
      have h0 := congrArg (fun d : DirectSum (J p₀.1) _ ↦ ((d p₀.2 : W p₀.1) : V)) hzJ0
      rw [hzJ_eval] at h0; exact Subtype.ext h0
    · exact DFinsupp.notMem_support_iff.mp hp₀
  · obtain ⟨zW, hzW⟩ := hW'.2.2 v
    choose zJ hzJ_eq using fun i : ι ↦ (hInt i).2 (zW i)
    let z : DirectSum (Σ i, J i) (fun p ↦ ↥(S p)) :=
      ∑ i ∈ zW.support, ∑ j ∈ (zJ i).support, DirectSum.of (fun p ↦ ↥(S p)) ⟨i, j⟩
        ⟨((zJ i j : W i) : V), AddSubgroup.mem_map.mpr ⟨zJ i j, (zJ i j).2, rfl⟩⟩
    refine ⟨z, ?_⟩
    dsimp only [z]; rw [map_sum]
    calc ∑ i ∈ zW.support, DirectSum.coeAddMonoidHom S
            (∑ j ∈ (zJ i).support, DirectSum.of (fun p ↦ ↥(S p)) ⟨i, j⟩ _)
        = ∑ i ∈ zW.support, ∑ j ∈ (zJ i).support, ((zJ i j : W i) : V) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
      _ = ∑ i ∈ zW.support, (zW i : V) := Finset.sum_congr rfl fun i _ ↦ by
          have h := congrArg Subtype.val (hzJ_eq i)
          simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using h
      _ = v := by simpa [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] using hzW

/-- **Remark 4.6(2)** (`\label{rem}`, combined internal direct sum): every left near-vector space
`V` decomposes as an internal direct sum over `Σ i : ι, J i` of additive subgroups
`(Q_{δ_{i,j} u_i}(W i)).map (W i).toAddSubgroup.subtype`, each canonically isomorphic to the
`(F_{δ_{i,j} u_i})_d`-vector space `Q_{δ_{i,j} u_i}(W i)` via `W i`'s subtype inclusion. -/
theorem remark_4_6_2_directSum (F : Type u) (V : Type v) [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] :
    ∃ (ι : Type v) (_ : DecidableEq ι) (W : ι → NearSubspace F V)
      (u : ∀ i, W i) (hu : ∀ i, u i ∈ quasiKernel F (W i)) (hu0 : ∀ i, u i ≠ 0)
      (J : ι → Type u) (_ : ∀ i, DecidableEq (J i))
      (b : ∀ i, Module.Basis (J i)
        (DistributiveSubring (InducedNearField F (u i) (hu i) (hu0 i)))ᵐᵒᵖ
        (InducedNearField F (u i) (hu i) (hu0 i)))
      (S : (Σ i : ι, J i) → AddSubgroup V),
      IsRegularDecompFamily F W ∧
      (∀ p : Σ i : ι, J i,
        S p = (quasiKernelAt F ((b p.1 p.2).val • u p.1)
          (smul_mem_quasiKernel (hu p.1) (b p.1 p.2).val)
          (NearVectorSpace.smul_ne_zero
            (fun h ↦ (b p.1).ne_zero p.2 (InducedNearField.ext h)) (hu0 p.1))).map
          (W p.1).toAddSubgroup.subtype ∧
        Nonempty (quasiKernelAt F ((b p.1 p.2).val • u p.1)
          (smul_mem_quasiKernel (hu p.1) (b p.1 p.2).val)
          (NearVectorSpace.smul_ne_zero
            (fun h ↦ (b p.1).ne_zero p.2 (InducedNearField.ext h)) (hu0 p.1)) ≃+ S p)) ∧
      DirectSum.IsInternal S := by
  classical
  obtain ⟨ι, _, W, hW, hdecomp⟩ := remark_4_6_2_twoLevel F V
  have h8 : ∀ i : ι, ∃ (u : W i) (hu : u ∈ quasiKernel F (W i)) (hu0 : u ≠ 0)
      (J : Type u) (_ : DecidableEq J)
      (b : Module.Basis J (DistributiveSubring (InducedNearField F u hu hu0))ᵐᵒᵖ
        (InducedNearField F u hu hu0)),
      (∀ j₁ j₂ : J, j₁ ≠ j₂ → addAt F ((b j₁).val • u) ≠ addAt F ((b j₂).val • u)) ∧
      DirectSum.IsInternal (fun j : J ↦ quasiKernelAt F ((b j).val • u)
        (smul_mem_quasiKernel hu (b j).val)
        (NearVectorSpace.smul_ne_zero (fun h ↦ b.ne_zero j (InducedNearField.ext h)) hu0)) :=
    fun i ↦ (thm43Cond8_iff F (W i)).mp (hdecomp i).2
  choose u hu hu0 J hdecJ b _ hInt using h8
  exact ⟨ι, inferInstance, W, u, hu, hu0, J, hdecJ, b, _, hW,
    fun p ↦ ⟨rfl, ⟨AddSubgroup.equivMapOfInjective _ _ Subtype.coe_injective⟩⟩,
    twoLevel_directSum_internal W hW u hu hu0 J b hInt⟩

end Remark46Two

/-! ### 3. Lemma 4.7: Regular decomposition of `span(v)` and element dimension -/

section Lemma47

private theorem isRegular_of_le {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    {W₁ W₂ : NearSubspace F V} (hle : W₁ ≤ W₂) (hreg : IsRegular F W₂) :
    IsRegular F W₁ := by
  rw [isRegular_def] at hreg ⊢
  intro u hu hu0 v hv hv0
  have hu₂ : (⟨(u : V), hle u.2⟩ : W₂) ∈ quasiKernel F W₂ :=
    (NearSubspace.mem_quasiKernel_coe_iff W₂).mpr
      ((NearSubspace.mem_quasiKernel_coe_iff W₁).mp hu)
  have hv₂ : (⟨(v : V), hle v.2⟩ : W₂) ∈ quasiKernel F W₂ :=
    (NearSubspace.mem_quasiKernel_coe_iff W₂).mpr
      ((NearSubspace.mem_quasiKernel_coe_iff W₁).mp hv)
  obtain ⟨lam, hlam, hcompat⟩ := (compatible_iff F _ _).mp (hreg _ hu₂
    (fun h ↦ hu0 (Subtype.ext (congrArg (Subtype.val : W₂ → V) h)))
    _ hv₂ (fun h ↦ hv0 (Subtype.ext (congrArg (Subtype.val : W₂ → V) h))))
  exact (compatible_iff F _ _).mpr ⟨lam, hlam, (NearSubspace.mem_quasiKernel_coe_iff W₁).mpr
    ((NearSubspace.mem_quasiKernel_coe_iff W₂).mp hcompat)⟩

private theorem mem_span_subspace_of_mem_span {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] (W : NearSubspace F V) {a : V} (ha : a ∈ W)
    {x : V} (hxW : x ∈ W) (hx : x ∈ NearSubspace.span F {a}) :
    (⟨x, hxW⟩ : W) ∈ NearSubspace.span F {(⟨a, ha⟩ : W)} := by
  have hsubW : AddSubgroup.closure {y : V | ∃ α : F, ∃ z ∈ ({a} : Set V), α • z = y} ≤
      W.toAddSubgroup :=
    (AddSubgroup.closure_le W.toAddSubgroup).mpr (by
      rintro _ ⟨α, z, hz, rfl⟩; rw [Set.mem_singleton_iff.mp hz]; exact W.smul_mem α ha)
  rw [← NearSubspace.mem_toAddSubgroup, NearSubspace.toAddSubgroup_span] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    rcases hy with ⟨α, z, hz, rfl⟩
    revert hxW; rw [Set.mem_singleton_iff.mp hz]; intro hxW
    exact (NearSubspace.span F {(⟨a, ha⟩ : W)}).smul_mem α (NearSubspace.subset_span rfl)
  | zero => exact (NearSubspace.span F {(⟨a, ha⟩ : W)}).zero_mem
  | add x₁ x₂ hx₁ hx₂ iha ihb =>
    exact (NearSubspace.span F {(⟨a, ha⟩ : W)}).add_mem (iha (hsubW hx₁)) (ihb (hsubW hx₂))
  | neg x₁ hx₁ ih =>
    exact (NearSubspace.span F {(⟨a, ha⟩ : W)}).neg_mem (ih (hsubW hx₁))

private theorem span_singleton_eq_top {F V : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] (v : V) :
    NearSubspace.span F {(⟨v, NearSubspace.subset_span rfl⟩ : NearSubspace.span F {v})} = ⊤ :=
  le_antisymm le_top fun x _ ↦ mem_span_subspace_of_mem_span (NearSubspace.span F {v})
    (NearSubspace.subset_span rfl) x.2 x.2

/-- Every regular component `c i` of `v` with respect to a regular decomposition family `W` lies
in `NearSubspace.span F {v}`. -/
theorem regularComponents_mem_span {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V} {c : ι → V}
    (hc : IsRegularComponents F W v c) (i : ι) : c i ∈ NearSubspace.span F {v} := by
  classical
  obtain ⟨hW, _, _, _⟩ := (isRegularComponents_iff F W v c).mp hc
  obtain ⟨Θ, hΘ_prop, hΘ_sum, _, _, hsup, _⟩ :=
    exists_finset_quasiKernel_sum_span_directSum (F := F) v
  obtain ⟨e, he⟩ := isRegularDecompFamily_equiv_compatClass hW
  let idx : Θ → ι := fun q ↦
    e.symm (Quotient.mk (compatibleSetoid F V) ⟨q.1, (hΘ_prop q.1 q.2).1, (hΘ_prop q.1 q.2).2⟩)
  let c' : ι → V := fun j ↦ ∑ q ∈ Finset.univ.filter (fun q : Θ ↦ idx q = j), (q : V)
  have hc'_reg : IsRegularComponents F W v c' := by
    refine (isRegularComponents_iff F W v c').mpr ⟨hW, fun j ↦ sum_mem fun q hq ↦ ?_, ?_, ?_⟩
    · rw [he j]
      exact mem_compatClassSubspace_of_mk_eq (hΘ_prop q.1 q.2).1 (hΘ_prop q.1 q.2).2
        (by rw [← (Finset.mem_filter.mp hq).2]; exact (e.apply_symm_apply _).symm)
    · refine ((Finset.univ : Finset Θ).image idx).finite_toSet.subset fun j hj ↦ ?_
      by_contra hnot
      have hfil : Finset.univ.filter (fun q : Θ ↦ idx q = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun q _ heq ↦
          hnot (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq⟩)
      exact hj (by dsimp only [c']; rw [hfil, Finset.sum_empty])
    · have hsupp : Function.support c' ⊆ (Finset.univ : Finset Θ).image idx := fun j hj ↦ by
        by_contra hnot
        have hfil : Finset.univ.filter (fun q : Θ ↦ idx q = j) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun q _ heq ↦
            hnot (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, heq⟩)
        exact hj (by dsimp only [c']; rw [hfil, Finset.sum_empty])
      rw [finsum_eq_sum_of_support_subset c' hsupp]
      calc ∑ j ∈ (Finset.univ : Finset Θ).image idx,
              ∑ q ∈ Finset.univ.filter (fun q : Θ ↦ idx q = j), (q : V)
          = ∑ q : Θ, (q : V) :=
            Finset.sum_fiberwise_of_maps_to (fun q hq ↦ Finset.mem_image_of_mem idx hq) _
        _ = ∑ q ∈ Θ, q := Finset.sum_coe_sort Θ (fun q ↦ q)
        _ = v := hΘ_sum.symm
  have hceq : c = c' := ((existsUnique_regularComponents hW v).unique hc hc'_reg)
  rw [hceq]
  refine sum_mem fun q _ ↦ ?_
  have hqle : NearSubspace.span F {(q : V)} ≤ NearSubspace.span F {v} :=
    hsup ▸ le_iSup (fun x : Θ ↦ NearSubspace.span F {(x : V)}) q
  exact hqle (NearSubspace.subset_span rfl)

private noncomputable def spanSubspaceEquiv {F V : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] (W₀ : NearSubspace F V) {a : V} (ha : a ∈ W₀) :
    NearVectorSpaceLinearEquiv F
      (NearSubspace.span F {(⟨a, ha⟩ : W₀)}) (NearSubspace.span F {a}) := by
  have hle : NearSubspace.span F {a} ≤ W₀ :=
    NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have hsub : ∀ x : NearSubspace.span F {(⟨a, ha⟩ : W₀)},
      ((x : W₀) : V) ∈ NearSubspace.span F {a} :=
    fun x ↦ by
      have hx := (NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr
        (by rw [SetLike.mem_coe, NearSubspace.mem_comap, NearSubspace.subtypeHom_apply]
            exact NearSubspace.subset_span rfl)) :
        NearSubspace.span F {(⟨a, ha⟩ : W₀)} ≤ (NearSubspace.span F {a}).comap W₀.subtypeHom) x.2
      simpa [NearSubspace.mem_comap, NearSubspace.subtypeHom_apply] using hx
  exact {
    toFun := fun x ↦ ⟨((x : W₀) : V), hsub x⟩
    invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, mem_span_subspace_of_mem_span W₀ ha (hle y.2) y.2⟩
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private theorem span_regularComponents_isInternal {F V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V}
    {c : ι → V} (hc : IsRegularComponents F W v c)
    (hcS : ∀ i : ι, c i ∈ NearSubspace.span F {v}) :
    DirectSum.IsInternal (fun i : {i : ι // c i ≠ 0} ↦
      NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : NearSubspace.span F {v})}) := by
  classical
  obtain ⟨hW, hcW, hcfin, hcsum⟩ := (isRegularComponents_iff F W v c).mp hc
  have hW' := (isRegularDecompFamily_def F W).mp hW
  let W₀ := NearSubspace.span F {v}
  let U : {i : ι // c i ≠ 0} → NearSubspace F W₀ :=
    fun i ↦ NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : W₀)}
  have hUW_mem : ∀ (i : {i : ι // c i ≠ 0}) (x : U i), ((x : W₀) : V) ∈ W i.1 := fun i x ↦
    NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr (hcW i.1))
      (show ((x : W₀) : V) ∈ NearSubspace.span F {c i.1} from
        (spanSubspaceEquiv W₀ (hcS i.1) ⟨x.1, x.2⟩).2)
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
  · rw [← sub_eq_zero] at hz ⊢; let z := z₁ - z₂
    have hz0 : DirectSum.coeAddMonoidHom U z = 0 := by rw [map_sub, hz]
    let zW : DirectSum ι (fun j ↦ ↥(W j)) :=
      ∑ i ∈ z.support, DirectSum.of (fun j ↦ ↥(W j)) i.1 ⟨((z i : W₀) : V), hUW_mem i (z i)⟩
    have hzW0 : DirectSum.coeAddMonoidHom W zW = 0 := by
      dsimp only [zW]; rw [map_sum]
      calc ∑ i ∈ z.support,
              DirectSum.coeAddMonoidHom W
                (DirectSum.of (fun j ↦ ↥(W j)) i.1 ⟨((z i : W₀) : V), hUW_mem i (z i)⟩)
          = ∑ i ∈ z.support, ((z i : W₀) : V) :=
            Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
        _ = ((DirectSum.coeAddMonoidHom U z : W₀) : V) := by
            rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, ← W₀.subtypeHom_apply,
              _root_.map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (W₀.subtypeHom_apply _).symm
        _ = 0 := by rw [hz0]; rfl
    have hzW_eq : zW = 0 := hW'.2.1 (hzW0.trans (map_zero _).symm)
    refine DFinsupp.ext fun i₀ ↦ ?_
    by_cases hi₀ : i₀ ∈ z.support
    · have heval : (zW i₀.1 : V) = ((z i₀ : W₀) : V) := by
        dsimp only [zW]
        rw [DirectSum.sum_apply, coe_finset_sum_subspace]
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
          have hne' : i.1 ≠ i₀.1 := fun h ↦ hne (Subtype.ext h)
          simp [DirectSum.of_eq_of_ne (β := fun j ↦ ↥(W j)) i.1 i₀.1 _ hne'.symm])
          (fun h ↦ absurd hi₀ h)]
        simp [DirectSum.of_eq_same]
      have h0 := congrArg (fun d : DirectSum ι (fun j ↦ ↥(W j)) ↦ (d i₀.1 : V)) hzW_eq
      rw [heval] at h0; exact Subtype.ext (Subtype.ext h0)
    · exact DFinsupp.notMem_support_iff.mp hi₀
  · let H : NearSubspace F W₀ :=
      { carrier := Set.range (DirectSum.coeAddMonoidHom U)
        zero_mem' := ⟨0, map_zero _⟩
        add_mem' := fun ⟨za, ha⟩ ⟨zb, hb⟩ ↦ ⟨za + zb, by rw [map_add, ha, hb]⟩
        neg_mem' := fun ⟨za, ha⟩ ↦ ⟨-za, by rw [map_neg, ha]⟩
        smul_mem' := fun α _ ⟨z, hz⟩ ↦ ⟨∑ i ∈ z.support, DirectSum.of (fun j ↦ ↥(U j)) i
            ⟨α • (z i : W₀), (U i).smul_mem α (z i).2⟩, by
          rw [← hz, map_sum, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum,
            NearVectorSpace.smul_finset_sum]
          exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ _ _⟩ }
    have hv_mem : (⟨v, NearSubspace.subset_span rfl⟩ : W₀) ∈ H := by
      let z₀ : DirectSum {i : ι // c i ≠ 0} (fun j ↦ ↥(U j)) :=
        ∑ i ∈ hcfin.toFinset.subtype (fun i ↦ c i ≠ 0),
          DirectSum.of (fun j ↦ ↥(U j)) i ⟨⟨c i.1, hcS i.1⟩, NearSubspace.subset_span rfl⟩
      refine ⟨z₀, Subtype.ext ?_⟩
      dsimp only [z₀]; rw [map_sum]
      have hcoe : ((∑ i ∈ hcfin.toFinset.subtype (fun i ↦ c i ≠ 0),
            DirectSum.coeAddMonoidHom U (DirectSum.of (fun j ↦ ↥(U j)) i
              ⟨⟨c i.1, hcS i.1⟩, NearSubspace.subset_span rfl⟩) : W₀) : V) =
          ∑ i ∈ hcfin.toFinset.subtype (fun i ↦ c i ≠ 0), c i.1 := by
        rw [← W₀.subtypeHom_apply, _root_.map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [DirectSum.coeAddMonoidHom_of, W₀.subtypeHom_apply]
      rw [hcoe, Finset.sum_subtype_eq_sum_filter]
      have hsupp : Function.support c ⊆ hcfin.toFinset := fun i hi ↦ hcfin.mem_toFinset.mpr hi
      have hfil : hcfin.toFinset.filter (fun i ↦ c i ≠ 0) = hcfin.toFinset :=
        Finset.filter_true_of_mem fun i hi ↦ hcfin.mem_toFinset.mp hi
      rw [hfil, ← hcsum]
      exact (finsum_eq_sum_of_support_subset c hsupp).symm
    have hH_top : H = ⊤ := le_antisymm le_top <| by
      rw [← span_singleton_eq_top (F := F) v]
      exact NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
    have hwH : w ∈ H := hH_top.symm ▸ NearSubspace.mem_top w
    exact hwH

private theorem span_regularComponents_isMaximalRegular {F V ι : Type*} [ScalarGroup F]
    [AddCommGroup V] [SMul F V] [NearVectorSpace F V] [DecidableEq ι]
    {W : ι → NearSubspace F V} {v : V} {c : ι → V} (hc : IsRegularComponents F W v c)
    (hcS : ∀ i : ι, c i ∈ NearSubspace.span F {v})
    (hU_int : DirectSum.IsInternal (fun i : {i : ι // c i ≠ 0} ↦
      NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : NearSubspace.span F {v})}))
    (i : {i : ι // c i ≠ 0}) :
    IsMaximalRegular F
      (NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : NearSubspace.span F {v})}) := by
  classical
  obtain ⟨hW, hcW, _, _⟩ := (isRegularComponents_iff F W v c).mp hc
  have hW' := (isRegularDecompFamily_def F W).mp hW
  let W₀ := NearSubspace.span F {v}
  let U : {i : ι // c i ≠ 0} → NearSubspace F W₀ :=
    fun i ↦ NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : W₀)}
  have hU_reg : IsRegular F (U i) :=
    (isRegular_iff_of_nearVectorSpaceEquiv (spanSubspaceEquiv W₀ (hcS i.1))).mpr
      (isRegular_of_le (NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr (hcW i.1)))
        ((isMaximalRegular_def F (W i.1)).mp (hW'.1 i.1)).2.1)
  have hU_ne_bot : U i ≠ ⊥ := fun hbot ↦ i.2 <| by
    have hmem : (⟨c i.1, hcS i.1⟩ : W₀) ∈ U i := NearSubspace.subset_span rfl
    rw [hbot, NearSubspace.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hUW_mem : ∀ (j : {i : ι // c i ≠ 0}) (x : U j), ((x : W₀) : V) ∈ W j.1 := fun j x ↦
    NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr (hcW j.1))
      (show ((x : W₀) : V) ∈ NearSubspace.span F {c j.1} from
        (spanSubspaceEquiv W₀ (hcS j.1) ⟨x.1, x.2⟩).2)
  rw [isMaximalRegular_def]
  refine ⟨hU_ne_bot, hU_reg, fun W' hle hreg' ↦ le_antisymm ?_ hle⟩
  change W'.toAddSubgroup ≤ (U i).toAddSubgroup
  rw [← NearSubspace.closure_inter_quasiKernel W', AddSubgroup.closure_le]
  rintro q ⟨hqW', hqQ⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · exact zero_mem _
  · obtain ⟨e, he⟩ := isRegularDecompFamily_equiv_compatClass hW
    let _ : Nontrivial (U i) := nontrivial_of_ne_bot hU_ne_bot
    obtain ⟨qᵢ₀, hqᵢ₀Q, hqᵢ₀0⟩ := exists_mem_quasiKernel_ne_zero (F := F) (V := U i)
    let qᵢ : W₀ := qᵢ₀.1
    have hqᵢW' : qᵢ ∈ W' := hle qᵢ₀.2
    have hqᵢQ_U : qᵢ ∈ quasiKernel F W₀ :=
      (NearSubspace.mem_quasiKernel_coe_iff (U i)).mp hqᵢ₀Q
    have hqᵢQ_V : (qᵢ : V) ∈ quasiKernel F V :=
      (NearSubspace.mem_quasiKernel_coe_iff W₀).mp hqᵢQ_U
    have hqᵢ0_W0 : qᵢ ≠ 0 := Subtype.coe_ne_coe.mpr hqᵢ₀0
    have hqᵢ0_V : (qᵢ : V) ≠ 0 := Subtype.coe_ne_coe.mpr hqᵢ0_W0
    rw [isRegular_def] at hreg'
    obtain ⟨lam, hlam, hcompat⟩ := (compatible_iff F _ _).mp (hreg' ⟨q, hqW'⟩
      ((NearSubspace.mem_quasiKernel_coe_iff W').mpr hqQ) (fun h ↦ hq0 (congrArg Subtype.val h))
      ⟨qᵢ, hqᵢW'⟩ ((NearSubspace.mem_quasiKernel_coe_iff W').mpr hqᵢQ_U)
      (fun h ↦ hqᵢ0_W0 (congrArg Subtype.val h)))
    have hwQ : (q : V) + lam • (qᵢ : V) ∈ quasiKernel F V :=
      (NearSubspace.mem_quasiKernel_coe_iff W₀).mp
        ((NearSubspace.mem_quasiKernel_coe_iff W').mp hcompat)
    have hqQ_V : (q : V) ∈ quasiKernel F V := (NearSubspace.mem_quasiKernel_coe_iff W₀).mp hqQ
    have hq0_V : (q : V) ≠ 0 := Subtype.coe_ne_coe.mpr hq0
    let k : ι := e.symm (Quotient.mk (compatibleSetoid F V) ⟨(q : V), hqQ_V, hq0_V⟩)
    have hqWk : (q : V) ∈ W k := by
      rw [he k]
      exact mem_compatClassSubspace_of_mk_eq hqQ_V hq0_V (e.apply_symm_apply _).symm
    have hkeq : k = i.1 := by
      by_contra hkne
      by_cases hw0 : (q : V) + lam • (qᵢ : V) = 0
      · have hd : DirectSum.of (fun m ↦ ↥(W m)) k ⟨(q : V), hqWk⟩ +
            DirectSum.of (fun m ↦ ↥(W m)) i.1
              ⟨lam • (qᵢ : V), (W i.1).smul_mem lam (hUW_mem i qᵢ₀)⟩ = 0 := hW'.2.1 (by
          rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of, map_zero]
          exact hw0)
        have hev := congrArg (fun d : DirectSum ι (fun m ↦ ↥(W m)) ↦ (d k : V)) hd
        rw [DFinsupp.add_apply, ← (W k).subtypeHom_apply, _root_.map_add,
          (W k).subtypeHom_apply, (W k).subtypeHom_apply, DirectSum.of_eq_same,
          DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) i.1 k _ hkne] at hev
        exact hq0_V (by simpa using hev)
      · let k' : ι :=
          e.symm (Quotient.mk (compatibleSetoid F V) ⟨(q : V) + lam • (qᵢ : V), hwQ, hw0⟩)
        have hwWk' : (q : V) + lam • (qᵢ : V) ∈ W k' := by
          rw [he k']
          exact mem_compatClassSubspace_of_mk_eq hwQ hw0 (e.apply_symm_apply _).symm
        have hd : DirectSum.of (fun m ↦ ↥(W m)) k ⟨(q : V), hqWk⟩ +
            DirectSum.of (fun m ↦ ↥(W m)) i.1
              ⟨lam • (qᵢ : V), (W i.1).smul_mem lam (hUW_mem i qᵢ₀)⟩ =
            DirectSum.of (fun m ↦ ↥(W m)) k' ⟨(q : V) + lam • (qᵢ : V), hwWk'⟩ := hW'.2.1 (by
          rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of,
            DirectSum.coeAddMonoidHom_of])
        by_cases hkk' : k = k'
        · have hk'i : k' ≠ i.1 := hkk' ▸ hkne
          have hev := congrArg (fun d : DirectSum ι (fun m ↦ ↥(W m)) ↦ (d i.1 : V)) hd
          rw [DFinsupp.add_apply, ← (W i.1).subtypeHom_apply, _root_.map_add,
            (W i.1).subtypeHom_apply, (W i.1).subtypeHom_apply,
            DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) k i.1 _ (Ne.symm hkne),
            DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) k' i.1 _ (Ne.symm hk'i)] at hev
          exact NearVectorSpace.smul_ne_zero hlam hqᵢ0_V (by simpa using hev)
        · have hev := congrArg (fun d : DirectSum ι (fun m ↦ ↥(W m)) ↦ (d k : V)) hd
          rw [DFinsupp.add_apply, ← (W k).subtypeHom_apply, _root_.map_add,
            (W k).subtypeHom_apply, (W k).subtypeHom_apply, DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) i.1 k _ hkne,
            DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) k' k _ hkk'] at hev
          exact hq0_V (by simpa using hev)
    have hqWi : (q : V) ∈ W i.1 := hkeq ▸ hqWk
    obtain ⟨z, hz⟩ := hU_int.2 q
    let zW : DirectSum ι (fun j ↦ ↥(W j)) :=
      ∑ j ∈ z.support, DirectSum.of (fun k ↦ ↥(W k)) j.1 ⟨((z j : W₀) : V), hUW_mem j (z j)⟩
    have hzW_eq : zW = DirectSum.of (fun k ↦ ↥(W k)) i.1 ⟨(q : V), hqWi⟩ := hW'.2.1 <| by
      rw [DirectSum.coeAddMonoidHom_of, map_sum]
      calc ∑ j ∈ z.support, DirectSum.coeAddMonoidHom W
              (DirectSum.of (fun k ↦ ↥(W k)) j.1 ⟨((z j : W₀) : V), hUW_mem j (z j)⟩)
          = ∑ j ∈ z.support, ((z j : W₀) : V) :=
            Finset.sum_congr rfl fun j _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
        _ = ((DirectSum.coeAddMonoidHom U z : W₀) : V) := by
            rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, ← W₀.subtypeHom_apply,
              _root_.map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (W₀.subtypeHom_apply _).symm
        _ = (q : V) := congrArg Subtype.val hz
    have hzi_only : ∀ j ∈ z.support, j = i := fun j hj ↦ by
      by_contra hne
      have hne1 : j.1 ≠ i.1 := fun h ↦ hne (Subtype.ext h)
      have heval : (zW j.1 : V) = ((z j : W₀) : V) := by
        dsimp only [zW]
        rw [DirectSum.sum_apply, coe_finset_sum_subspace]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
          have hkj' : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
          simp [DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) k.1 j.1 _ hkj'.symm])
          (fun h ↦ absurd hj h)]
        simp [DirectSum.of_eq_same]
      have h0 : (zW j.1 : V) = 0 := by
        rw [hzW_eq, DirectSum.of_eq_of_ne (β := fun m ↦ ↥(W m)) i.1 j.1 _ hne1]; rfl
      exact (DFinsupp.mem_support_toFun z j).mp hj
        (Subtype.ext (Subtype.ext (heval.symm.trans h0)))
    have hq_eq : q = (z i : W₀) := by
      rw [← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      by_cases hi : i ∈ z.support
      · rw [Finset.sum_eq_single i (fun j hj hne ↦ absurd (hzi_only j hj) hne)
          (fun h ↦ absurd hi h)]
      · rw [Finset.sum_eq_zero (fun j hj ↦ absurd (hzi_only j hj) (fun h ↦ hi (h ▸ hj))),
          DFinsupp.notMem_support_iff.mp hi]; rfl
    rw [hq_eq]; exact (z i).2

private theorem regularComponents_injective {F V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V}
    {c : ι → V} (hc : IsRegularComponents F W v c) {i j : ι} (hi0 : c i ≠ 0) (hij : c i = c j) :
    i = j := by
  obtain ⟨hW, hcW, _, _⟩ := (isRegularComponents_iff F W v c).mp hc
  have hW' := (isRegularDecompFamily_def F W).mp hW
  by_contra hne
  have h0 : DirectSum.of (fun k ↦ ↥(W k)) i ⟨c i, hcW i⟩ -
      DirectSum.of (fun k ↦ ↥(W k)) j ⟨c j, hcW j⟩ = 0 := hW'.2.1 (by
    rw [map_sub, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    change c i - c j = 0
    rw [hij, sub_self])
  have hev := congrArg (fun d : DirectSum ι (fun k ↦ ↥(W k)) ↦ ((d i : W i) : V)) h0
  have hlhs : (((DirectSum.of (fun k ↦ ↥(W k)) i ⟨c i, hcW i⟩ -
      DirectSum.of (fun k ↦ ↥(W k)) j ⟨c j, hcW j⟩) i : W i) : V) = c i := by
    rw [DFinsupp.sub_apply, AddSubgroupClass.coe_sub, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne (β := fun k ↦ ↥(W k)) j i _ hne]
    simp
  have hrhs : (((0 : DirectSum ι (fun k ↦ ↥(W k))) i : W i) : V) = 0 := rfl
  exact hi0 (hlhs.symm.trans (hev.trans hrhs))

private theorem elemDim_regularComponents_sum {F V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V}
    {c : ι → V} (hc : IsRegularComponents F W v c)
    (hcfin : Set.Finite {i : ι | c i ≠ 0}) :
    elemDim F v = ∑ i ∈ hcfin.toFinset, elemDim F (c i) := by
  classical
  obtain ⟨hW, hcW, _, hcsum⟩ := (isRegularComponents_iff F W v c).mp hc
  let sfin := hcfin.toFinset
  let zC : DirectSum ι (fun j ↦ ↥(W j)) :=
    ∑ i ∈ sfin, DirectSum.of (fun j ↦ ↥(W j)) i ⟨c i, hcW i⟩
  have hzC_apply : ∀ i : ι, (zC i : V) = c i := fun i ↦ by
    dsimp only [zC]
    rw [DirectSum.sum_apply, coe_finset_sum_subspace]
    by_cases hi : i ∈ sfin
    · rw [Finset.sum_eq_single i (fun k _ hne ↦ by
          simp [DirectSum.of_eq_of_ne (β := fun j ↦ ↥(W j)) k i _ hne.symm])
          (fun h ↦ absurd hi h),
        DirectSum.of_eq_same]
    · have hci0 : c i = 0 := by
        by_contra hne; exact hi (hcfin.mem_toFinset.mpr hne)
      rw [Finset.sum_eq_zero fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          simp [DirectSum.of_eq_of_ne (β := fun j ↦ ↥(W j)) k i _ hki.symm], hci0]
  have hzC_supp : zC.support = sfin := by
    ext i; rw [DFinsupp.mem_support_iff]
    exact ⟨fun h ↦ hcfin.mem_toFinset.mpr fun h0 ↦ h (Subtype.ext ((hzC_apply i).trans h0)),
      fun hi h0 ↦ (hcfin.mem_toFinset.mp hi) ((hzC_apply i).symm.trans (congrArg Subtype.val h0))⟩
  have hzC_sum : DirectSum.coeAddMonoidHom W zC = v := by
    dsimp only [zC]; rw [map_sum]
    calc ∑ i ∈ sfin, DirectSum.coeAddMonoidHom W (DirectSum.of (fun j ↦ ↥(W j)) i ⟨c i, hcW i⟩)
        = ∑ i ∈ sfin, c i := Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of _ _ _
      _ = ∑ᶠ i, c i := (finsum_eq_sum_of_support_subset c fun i hi ↦
          hcfin.mem_toFinset.mpr hi).symm
      _ = v := hcsum
  rw [← hzC_sum, elemDim_directSum_of_isRegularDecompFamily hW zC, hzC_supp]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (elemDim F) (hzC_apply i)

private theorem elemDim_regularComponents {F V ι : Type*} [ScalarGroup F] [AddCommGroup V]
    [SMul F V] [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V}
    {c : ι → V} (hc : IsRegularComponents F W v c)
    (hcfin : Set.Finite {i : ι | c i ≠ 0}) :
    elemDim F v = ∑ᶠ i, elemDim F (c i) ∧
    elemDim F v = ∑ i ∈ hcfin.toFinset, elemDim F (c i) ∧
    hcfin.toFinset.card ≤ elemDim F v ∧
    Nat.card {i : ι // c i ≠ 0} ≤ elemDim F v ∧
    Nat.card {x : V // ∃ i : ι, c i = x ∧ x ≠ 0} ≤ elemDim F v := by
  classical
  have hdim_z : elemDim F v = ∑ i ∈ hcfin.toFinset, elemDim F (c i) :=
    elemDim_regularComponents_sum hc hcfin
  have hdim_finsum : elemDim F v = ∑ᶠ i, elemDim F (c i) := by
    rw [hdim_z]; refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
    exact hcfin.mem_toFinset.mpr fun h0 ↦ hi (by simp [h0])
  have hle_sfin : hcfin.toFinset.card ≤ elemDim F v := by
    rw [hdim_z, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi ↦
      Nat.pos_of_ne_zero fun h0 ↦ (hcfin.mem_toFinset.mp hi) (elemDim_eq_zero_iff.mp h0)
  let e_idx : {i : ι // c i ≠ 0} ≃ ↥hcfin.toFinset :=
    { toFun := fun i ↦ ⟨i.1, hcfin.mem_toFinset.mpr i.2⟩
      invFun := fun i ↦ ⟨i.1, hcfin.mem_toFinset.mp i.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcard_idx : Nat.card {i : ι // c i ≠ 0} = hcfin.toFinset.card := by
    rw [Nat.card_congr e_idx, Nat.card_eq_fintype_card, Fintype.card_coe]
  let e_val : {i : ι // c i ≠ 0} ≃ {x : V // ∃ i : ι, c i = x ∧ x ≠ 0} :=
    { toFun := fun i ↦ ⟨c i.1, i.1, rfl, i.2⟩
      invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1.symm ▸ x.2.choose_spec.2⟩
      left_inv := fun i ↦ Subtype.ext (regularComponents_injective hc i.2
        (⟨i.1, rfl, i.2⟩ : ∃ j : ι, c j = c i.1 ∧ c i.1 ≠ 0).choose_spec.1.symm).symm
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec.1 }
  have hcard_val : Nat.card {x : V // ∃ i : ι, c i = x ∧ x ≠ 0} = hcfin.toFinset.card := by
    rw [← Nat.card_congr e_val, hcard_idx]
  refine ⟨hdim_finsum, hdim_z, hle_sfin, ?_, ?_⟩
  · rw [hcard_idx]; exact hle_sfin
  · rw [hcard_val]; exact hle_sfin

/-- **Lemma 4.7** (`\label{spanfamily}`, sharp support repair): given `v : V`, a regular
decomposition family `W : ι → NearSubspace F V`, and regular components `c : ι → V`, let
`S := {i : ι // c i ≠ 0}` be the nonzero support. Then:
1. Each `c i` belongs to `NearSubspace.span F {v}`, and
   `i ↦ NearSubspace.span F {(⟨c i.1, _⟩ : NearSubspace.span F {v})}` over `S` is a regular
   decomposition family of `NearSubspace.span F {v}`.
2. `elemDim F v = ∑ᶠ i, elemDim F (c i) = ∑ i ∈ hcfin.toFinset, elemDim F (c i)`, and
   `elemDim F v ≥ hcfin.toFinset.card = Nat.card {i : ι // c i ≠ 0} =
   Nat.card {x : V // ∃ i, c i = x ∧ x ≠ 0}`. -/
theorem lemma_4_7 {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V} {c : ι → V}
    (hc : IsRegularComponents F W v c) :
    IsRegularDecompFamily F
      (fun i : {i : ι // c i ≠ 0} ↦
        NearSubspace.span F
          {(⟨c i.1, regularComponents_mem_span hc i.1⟩ : NearSubspace.span F {v})}) ∧
    elemDim F v = ∑ᶠ i, elemDim F (c i) ∧
    elemDim F v =
      ∑ i ∈ ((isRegularComponents_iff F W v c).mp hc).2.2.1.toFinset, elemDim F (c i) ∧
    ((isRegularComponents_iff F W v c).mp hc).2.2.1.toFinset.card ≤ elemDim F v ∧
    Nat.card {i : ι // c i ≠ 0} ≤ elemDim F v ∧
    Nat.card {x : V // ∃ i : ι, c i = x ∧ x ≠ 0} ≤ elemDim F v := by
  have hcS : ∀ i : ι, c i ∈ NearSubspace.span F {v} := regularComponents_mem_span hc
  have hcfin : Set.Finite {i : ι | c i ≠ 0} := ((isRegularComponents_iff F W v c).mp hc).2.2.1
  have hU_int : DirectSum.IsInternal (fun i : {i : ι // c i ≠ 0} ↦
      NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : NearSubspace.span F {v})}) :=
    span_regularComponents_isInternal hc hcS
  have hU_max : ∀ i : {i : ι // c i ≠ 0}, IsMaximalRegular F
      (NearSubspace.span F {(⟨c i.1, hcS i.1⟩ : NearSubspace.span F {v})}) :=
    span_regularComponents_isMaximalRegular hc hcS hU_int
  have hdim := elemDim_regularComponents hc hcfin
  refine ⟨?_, hdim.1, hdim.2.1, hdim.2.2.1, hdim.2.2.2.1, hdim.2.2.2.2⟩
  rw [isRegularDecompFamily_def]
  exact ⟨hU_max, hU_int⟩

/-- **Lemma 4.7** (`\label{spanfamily}`, nonvanishing-components specialization): when every
regular component `c i` of `v` is nonzero, `{NearSubspace.span F {⟨c i, _⟩}}_{i : ι}` is directly
a regular decomposition family of `NearSubspace.span F {v}` indexed by `ι`. -/
theorem lemma_4_7_of_ne_zero {F V ι : Type*} [ScalarGroup F] [AddCommGroup V] [SMul F V]
    [NearVectorSpace F V] [DecidableEq ι] {W : ι → NearSubspace F V} {v : V} {c : ι → V}
    (hc : IsRegularComponents F W v c) (hcnz : ∀ i : ι, c i ≠ 0) :
    IsRegularDecompFamily F
      (fun i : ι ↦ NearSubspace.span F
        {(⟨c i, regularComponents_mem_span hc i⟩ : NearSubspace.span F {v})}) ∧
    elemDim F v = ∑ᶠ i, elemDim F (c i) ∧
    Nat.card ι ≤ elemDim F v := by
  classical
  have hcS : ∀ i : ι, c i ∈ NearSubspace.span F {v} := regularComponents_mem_span hc
  obtain ⟨hfam, hdim, _, _, hcard, _⟩ := lemma_4_7 hc
  have hfam' := (isRegularDecompFamily_def F _).mp hfam
  let U := fun j : {i : ι // c i ≠ 0} ↦
    NearSubspace.span F {(⟨c j.1, hcS j.1⟩ : NearSubspace.span F {v})}
  let U₀ := fun i : ι ↦ NearSubspace.span F {(⟨c i, hcS i⟩ : NearSubspace.span F {v})}
  let e : {i : ι // c i ≠ 0} ≃ ι := Equiv.subtypeUnivEquiv hcnz
  have hdecomp : IsRegularDecompFamily F U₀ := by
    rw [isRegularDecompFamily_def]
    refine ⟨fun i ↦ hfam'.1 (e.symm i), ?_⟩
    let toU : DirectSum ι (fun i ↦ ↥(U₀ i)) →+ DirectSum {i : ι // c i ≠ 0} (fun j ↦ ↥(U j)) :=
      DirectSum.toAddMonoid fun i ↦ DirectSum.of (fun j ↦ ↥(U j)) ⟨i, hcnz i⟩
    let ofU : DirectSum {i : ι // c i ≠ 0} (fun j ↦ ↥(U j)) →+ DirectSum ι (fun i ↦ ↥(U₀ i)) :=
      DirectSum.toAddMonoid fun j ↦ DirectSum.of (fun i ↦ ↥(U₀ i)) j.1
    have hbij : Function.Bijective toU := by
      refine Function.bijective_iff_has_inverse.mpr ⟨ofU, ?_, ?_⟩
      · intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of i x => simp [toU, ofU]
        | add a b ha hb => simp [map_add, ha, hb]
      · intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of j x => simp [toU, ofU]
        | add a b ha hb => simp [map_add, ha, hb]
    have hcomp : DirectSum.coeAddMonoidHom U₀ = (DirectSum.coeAddMonoidHom U).comp toU := by
      ext i x; simp [toU, U, U₀]
    change Function.Bijective (DirectSum.coeAddMonoidHom U₀)
    rw [hcomp]; exact hfam'.2.comp hbij
  refine ⟨hdecomp, hdim, ?_⟩
  rwa [Nat.card_congr e.symm]

end Lemma47

end Papers.arxiv_2407_17134
