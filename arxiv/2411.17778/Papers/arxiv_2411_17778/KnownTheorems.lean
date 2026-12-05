module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.BiSC
public import PaperLib.Combinatorics.PermutationPattern.StackSort
public import PaperLib.Combinatorics.PermutationPattern.Baxter
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rediscovery of Known Mesh-Pattern Theorems via BiSC

Formalization in Lean under standard Lean axioms of all six known pattern-characterization rows of
Table 1, proving all-`n` mesh-avoidance equivalences, minimal mesh-basis
properties (`IsMeshBasis`), and concrete `BiSC` rediscovery theorems: smooth Schubert-variety
pattern class (`1324, 2143` at `(4, 4)`), forest-like permutations (`1324, (2143, {(2, 2)})` at
`(5, 4)`), Baxter permutations (`(2413, {(2, 2)}), (3142, {(2, 2)})` at `(5, 4)`), Knuth
`1`-stack-sortable (`231` at `(3, 3)`), West-`2`-stack-sortable (`2341, (3241, {(1, 4)})` at
`(5, 4)`), and Sundaram simsun (`(321, {(1, 0), (1, 1), (2, 2)})` at `(5, 3)`).

## Main declarations

- **Smooth & forest-like**: `perm2143`, `smoothPatternBasis`, `isMeshBasis_smoothPatternBasis`,
  `biscOnSet_smooth_four_four`, `IsDominanceCover`, `dominanceHasseGraph`, `IsForestLikePerm`,
  `forestLikeMesh2143`, `forestLikeBasis`, `isForestLikePerm_iff_avoidsMesh`,
  `isMeshBasis_forestLikeBasis`, `biscOnSet_forestLike_five_four`.
- **Baxter, stack-sortable & simsun**: `baxterMesh2413`, `baxterMesh3142`, `baxterBasis`,
  `isBaxterPerm_iff_avoidsMesh`, `isMeshBasis_baxterBasis`, `biscOnSet_baxter_five_four`,
  `isStackSortable_one_iff_avoidsMesh`, `biscOnSet_stackSortable_three`, `westBasis`,
  `isStackSortable_two_iff_avoidsMesh`, `isMeshBasis_westBasis`, `biscOnSet_west_five_four`,
  `restrictValuesLt`, `HasDoubleDescent`, `IsSimsunPerm`, `simsunMesh321`,
  `isSimsunPerm_iff_avoidsMesh`, `isMeshBasis_simsun`, `biscOnSet_simsun_five_three`.

## Source correspondence

Corresponds to `bisc_subm.tex` (`arXiv:2411.17778v1`), Section 1
Table 1 (`\label{tab:props}`, lines 128–145) and Section 2 (`\label{sec:grim}`, lines 240–288).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

/-! ### Shared Mesh-Basis and Length-`4` Occurrence Helpers -/

private lemma isMeshBasis_singleton {mp : MeshPattern} :
    IsMeshBasis ({mp} : Set MeshPattern) (avoidsSet ({mp} : Set MeshPattern)) := by
  refine ⟨rfl, fun P' ⟨hsub, hnot⟩ hEq ↦ ?_⟩
  have hP' : P' = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hnot fun y hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ (Set.mem_singleton_iff.mp (hsub hx)) ▸ hx
  subst hP'
  have h1 : mp.patt ∈ avoidsSet (∅ : Set MeshPattern) := fun _ h ↦ absurd h (Set.notMem_empty _)
  exact (hEq ▸ h1) mp (Set.mem_singleton mp) (containsMesh_self mp)

private lemma isMeshBasis_pair {m₁ m₂ : MeshPattern} (h₁ : AvoidsMesh m₁.patt m₂)
    (h₂ : AvoidsMesh m₂.patt m₁) :
    IsMeshBasis ({m₁, m₂} : Set MeshPattern) (avoidsSet ({m₁, m₂} : Set MeshPattern)) := by
  refine ⟨rfl, fun P' ⟨hsub, hnot⟩ hEq ↦ ?_⟩
  by_cases hm₁ : m₁ ∈ P'
  · have hm₂ : m₂ ∉ P' := fun hm₂ ↦ hnot fun x hx ↦ by
      rcases hx with rfl | rfl <;> [exact hm₁; exact hm₂]
    have hp₂ : m₂.patt ∈ avoidsSet P' := fun x hx ↦ by
      rcases hsub hx with rfl | rfl
      · exact h₂
      · exact absurd hx hm₂
    exact (hEq ▸ hp₂) m₂ (Or.inr rfl) (containsMesh_self m₂)
  · have hp₁ : m₁.patt ∈ avoidsSet P' := fun x hx ↦ by
      rcases hsub hx with rfl | rfl
      · exact absurd hx hm₁
      · exact h₁
    exact (hEq ▸ hp₁) m₁ (Or.inl rfl) (containsMesh_self m₁)

private def embQuad {n : ℕ} {i₁ i₂ i₃ i₄ : Fin n} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (h34 : i₃ < i₄) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun r : Fin 4 ↦ match r with | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃ | ⟨3, _⟩ => i₄)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private lemma card_fin4_filter (P : Fin 4 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
        (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.filter_insert, Finset.filter_insert, Finset.filter_insert,
    Finset.filter_singleton]; split_ifs <;> simp

private lemma fin_sum4_val_of_lt {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) =
      if d < x then 4 else if c < x then 3 else if b < x then 2 else if a < x then 1 else 0 := by
  have habv : a.val < b.val := hab
  have hbcv : b.val < c.val := hbc
  have hcdv : c.val < d.val := hcd
  simp only [Fin.lt_def]
  by_cases ha : a.val < x.val <;> by_cases hb : b.val < x.val <;>
    by_cases hc : c.val < x.val <;> by_cases hd : d.val < x.val <;>
    simp only [ha, hb, hc, hd, ↓reduceIte] <;> omega

private lemma fin_sum4_eq_two_iff {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hxc : c ≠ x) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) = 2 ↔ b < x ∧ x < c := by
  rw [fin_sum4_val_of_lt hab hbc hcd]
  refine ⟨fun h ↦ by split_ifs at h <;> omega, fun ⟨hbx, hxc'⟩ ↦ ?_⟩
  simp [not_lt_of_gt (hxc'.trans hcd), not_lt_of_gt hxc', hbx]

private lemma subpermAt_eq_of_len_four_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : FinPerm) (hp : p.len = 4) (a b c d : Fin 4)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (hs3 : p.perm.symm (Fin.cast hp.symm 3) = Fin.cast hp.symm d)
    (e : Fin p.len ↪o Fin n) :
    (ofPerm σ).subpermAt e = p ↔
      σ (e (Fin.cast hp.symm a)) < σ (e (Fin.cast hp.symm b)) ∧
        σ (e (Fin.cast hp.symm b)) < σ (e (Fin.cast hp.symm c)) ∧
        σ (e (Fin.cast hp.symm c)) < σ (e (Fin.cast hp.symm d)) := by
  cases p with
  | mk l q =>
    dsimp only at hp hs0 hs1 hs2 hs3; subst hp
    simp only [Fin.cast_refl, id_eq] at hs0 hs1 hs2 hs3 ⊢
    have hq_ab : q a < q b := by rw [← hs0, ← hs1, q.apply_symm_apply, q.apply_symm_apply]; decide
    have hq_bc : q b < q c := by rw [← hs1, ← hs2, q.apply_symm_apply, q.apply_symm_apply]; decide
    have hq_cd : q c < q d := by rw [← hs2, ← hs3, q.apply_symm_apply, q.apply_symm_apply]; decide
    constructor
    · intro hsub
      have hiso := isOrderIsomorphic_of_subpermAt_eq (π := ofPerm σ) (p := ⟨4, q⟩) e hsub
      exact ⟨(hiso a b).mpr hq_ab, (hiso b c).mpr hq_bc, (hiso c d).mpr hq_cd⟩
    · rintro ⟨hv1, hv2, hv3⟩
      have hsm : StrictMono (fun x : Fin 4 ↦ σ (e (q.symm x))) := by
        rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r
        · change σ (e (q.symm 0)) < σ (e (q.symm 1)); rw [hs0, hs1]; exact hv1
        · change σ (e (q.symm 1)) < σ (e (q.symm 2)); rw [hs1, hs2]; exact hv2
        · change σ (e (q.symm 2)) < σ (e (q.symm 3)); rw [hs2, hs3]; exact hv3
      refine (flattenTuple_eq_of_isOrderIsomorphic (π := ⟨4, q⟩)
        (σ.injective.comp e.injective) rfl fun u w ↦ ?_).symm
      have := (hsm.lt_iff_lt (a := q u) (b := q w)).symm
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this

private lemma containsClassical_four_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : FinPerm) (hp : p.len = 4) (a b c d : Fin 4)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (hs3 : p.perm.symm (Fin.cast hp.symm 3) = Fin.cast hp.symm d) :
    ContainsClassical (ofPerm σ) p ↔
      ∃ v : Fin 4 → Fin n, v 0 < v 1 ∧ v 1 < v 2 ∧ v 2 < v 3 ∧
        σ (v a) < σ (v b) ∧ σ (v b) < σ (v c) ∧ σ (v c) < σ (v d) := by
  cases p with
  | mk l q =>
    dsimp only at hp; subst hp; rw [containsClassical_def]
    change (∃ e : Fin 4 ↪o Fin n, (ofPerm σ).subpermAt e = ⟨4, q⟩) ↔ _
    constructor
    · rintro ⟨e, hsub⟩
      rcases (subpermAt_eq_of_len_four_iff σ ⟨4, q⟩ rfl a b c d hs0 hs1 hs2 hs3 e).mp hsub with
        ⟨hv1, hv2, hv3⟩
      exact ⟨e, e.strictMono (by decide : (0 : Fin 4) < 1),
        e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3),
        hv1, hv2, hv3⟩
    · rintro ⟨v, h01, h12, h23, hv1, hv2, hv3⟩
      let e : Fin 4 ↪o Fin n := embQuad h01 h12 h23
      have hev : ∀ r : Fin 4, e r = v r := fun r ↦ by fin_cases r <;> rfl
      exact ⟨e, (subpermAt_eq_of_len_four_iff σ ⟨4, q⟩ rfl a b c d hs0 hs1 hs2 hs3 e).mpr
        ⟨by simpa [hev] using hv1, by simpa [hev] using hv2, by simpa [hev] using hv3⟩⟩

private lemma containsMesh_mkMesh4_22_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (p : FinPerm) (hp : p.len = 4) (a b c d : Fin 4)
    (hs0 : p.perm.symm (Fin.cast hp.symm 0) = Fin.cast hp.symm a)
    (hs1 : p.perm.symm (Fin.cast hp.symm 1) = Fin.cast hp.symm b)
    (hs2 : p.perm.symm (Fin.cast hp.symm 2) = Fin.cast hp.symm c)
    (hs3 : p.perm.symm (Fin.cast hp.symm 3) = Fin.cast hp.symm d)
    (hperm : ∀ P : Fin 4 → ℕ, P 0 + P 1 + P 2 + P 3 = P a + P b + P c + P d) :
    ContainsMesh (ofPerm σ) (mkMesh p [(2, 2)]) ↔
      ∃ v : Fin 4 → Fin n, v 0 < v 1 ∧ v 1 < v 2 ∧ v 2 < v 3 ∧
        σ (v a) < σ (v b) ∧ σ (v b) < σ (v c) ∧ σ (v c) < σ (v d) ∧
        ∀ z : Fin n, v 1 < z → z < v 2 → ¬ (σ (v b) < σ z ∧ σ z < σ (v c)) := by
  cases p with
  | mk l q =>
    dsimp only at hp; subst hp
    have hbox22 : ∀ (e : Fin 4 ↪o Fin n), σ (e a) < σ (e b) → σ (e b) < σ (e c) →
        σ (e c) < σ (e d) → ∀ {z : Fin n}, (∀ r : Fin 4, e r ≠ z) →
        (((gridBox (ofPerm σ) e z).1.val = 2 ∧ (gridBox (ofPerm σ) e z).2.val = 2) ↔
          e 1 < z ∧ z < e 2 ∧ σ (e b) < σ z ∧ σ z < σ (e c)) := by
      intro e hvab hvbc hvcd z hz
      have hfst : (gridBox (ofPerm σ) e z).1.val = 2 ↔ e 1 < z ∧ z < e 2 := by
        change (Finset.univ.filter (fun r : Fin 4 ↦ e r < z)).card = 2 ↔ _
        rw [card_fin4_filter]
        exact fin_sum4_eq_two_iff (e.strictMono (by decide : (0 : Fin 4) < 1))
          (e.strictMono (by decide : (1 : Fin 4) < 2)) (e.strictMono (by decide : (2 : Fin 4) < 3))
          (hz 2)
      have hsnd : (gridBox (ofPerm σ) e z).2.val = 2 ↔ σ (e b) < σ z ∧ σ z < σ (e c) := by
        change (Finset.univ.filter (fun r : Fin 4 ↦ σ (e r) < σ z)).card = 2 ↔ _
        rw [card_fin4_filter, hperm (fun r ↦ if σ (e r) < σ z then 1 else 0)]
        exact fin_sum4_eq_two_iff hvab hvbc hvcd (fun h ↦ hz c (σ.injective h))
      rw [hfst, hsnd, and_assoc]
    rw [containsMesh_def]
    change (∃ e : Fin 4 ↪o Fin n, IsMeshOccurrence (ofPerm σ) (mkMesh ⟨4, q⟩ [(2, 2)]) e) ↔ _
    constructor
    · rintro ⟨e, hocc_def⟩
      rcases (isMeshOccurrence_def (ofPerm σ) (mkMesh ⟨4, q⟩ [(2, 2)]) e).mp hocc_def with
        ⟨hsub, hocc⟩
      rcases (subpermAt_eq_of_len_four_iff σ ⟨4, q⟩ rfl a b c d hs0 hs1 hs2 hs3 e).mp hsub with
        ⟨hv1, hv2, hv3⟩
      refine ⟨e, e.strictMono (by decide : (0 : Fin 4) < 1),
        e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3),
        hv1, hv2, hv3, fun z hz1 hz2 ⟨hb1, hb2⟩ ↦ ?_⟩
      have hz : ∀ r : Fin 4, e r ≠ z := fun r ↦ by
        fin_cases r
        · exact ((e.strictMono (by decide : (0 : Fin 4) < 1)).trans hz1).ne
        · exact hz1.ne
        · exact hz2.ne'
        · exact (hz2.trans (e.strictMono (by decide : (2 : Fin 4) < 3))).ne'
      have h22 := (hbox22 e hv1 hv2 hv3 hz).mpr ⟨hz1, hz2, hb1, hb2⟩
      exact hocc z hz ((mem_shading_mkMesh (p := ⟨4, q⟩) (boxes := [(2, 2)])).mpr
        (List.mem_singleton.mpr (Prod.ext h22.1 h22.2)))
    · rintro ⟨v, h01, h12, h23, hv1, hv2, hv3, hforb⟩
      let e : Fin 4 ↪o Fin n := embQuad h01 h12 h23
      have hev : ∀ r : Fin 4, e r = v r := fun r ↦ by fin_cases r <;> rfl
      have hsub := (subpermAt_eq_of_len_four_iff σ ⟨4, q⟩ rfl a b c d hs0 hs1 hs2 hs3 e).mpr
        ⟨by simpa [hev] using hv1, by simpa [hev] using hv2, by simpa [hev] using hv3⟩
      refine ⟨e, (isMeshOccurrence_def (ofPerm σ) (mkMesh ⟨4, q⟩ [(2, 2)]) e).mpr
        ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
      have h22 := (mem_shading_mkMesh (p := ⟨4, q⟩) (boxes := [(2, 2)])).mp hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at h22
      rcases (hbox22 e (by simpa [hev] using hv1) (by simpa [hev] using hv2)
        (by simpa [hev] using hv3) hz).mp h22 with ⟨hz1, hz2, hb1, hb2⟩
      exact hforb z (hev 1 ▸ hz1) (hev 2 ▸ hz2) ⟨hev b ▸ hb1, hev c ▸ hb2⟩

/-! ### 1. Smooth Schubert-Variety Pattern Class (`1324, 2143`, Table 1 Row 1) -/

/-- The finite permutation `2143`. -/
def perm2143 : FinPerm := ofOneLine [2, 1, 4, 3] (by decide) (by decide)
@[simp] theorem len_perm2143 : perm2143.len = 4 := rfl

/-- The Lakshmibai–Sandhya classical mesh basis `{1324, 2143}` (`\label{tab:props}`, row 1). -/
def smoothPatternBasis : Finset MeshPattern := {classicalMesh perm1324, classicalMesh perm2143}

/-- `smoothPatternBasis` is a minimal mesh-pattern basis for its avoidance class. -/
theorem isMeshBasis_smoothPatternBasis :
    IsMeshBasis (smoothPatternBasis : Set MeshPattern)
      (avoidsSet (smoothPatternBasis : Set MeshPattern)) := by
  rw [smoothPatternBasis, Finset.coe_insert, Finset.coe_singleton]
  exact isMeshBasis_pair (by decide) (by decide)

private def avoidsSmoothBool (π : FinPerm) : Bool :=
  avoidsClassicalBool π perm1324 && avoidsClassicalBool π perm2143
private lemma avoidsSmoothBool_eq_true_iff (π : FinPerm) :
    avoidsSmoothBool π = true ↔ π ∈ avoidsSet (smoothPatternBasis : Set MeshPattern) := by
  simp only [avoidsSmoothBool, Bool.and_eq_true, avoidsClassicalBool_eq_true_iff,
    smoothPatternBasis, Finset.coe_insert, Finset.coe_singleton, mem_avoidsSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, avoidsMesh_iff,
    containsMesh_classicalMesh_iff, avoidsClassical_iff]

/-- `BiSC` on `avoidsSet smoothPatternBasis` at `(4, 4)` recovers `smoothPatternBasis`. -/
theorem biscOnSet_smooth_four_four :
    biscOnSet (avoidsSet (smoothPatternBasis : Set MeshPattern)) 4 4 = smoothPatternBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset avoidsSmoothBool_eq_true_iff, smoothPatternBasis]
  exact toFinset_eq_pair_of_eq (by decide)

/-- Global recovery of `avoidsSet smoothPatternBasis` from `biscOnSet` at `(n, m) = (4, 4)`. -/
theorem smoothSet_eq_avoidsSet_biscOnSet :
    avoidsSet (smoothPatternBasis : Set MeshPattern) =
      avoidsSet (biscOnSet (avoidsSet (smoothPatternBasis : Set MeshPattern)) 4 4 :
        Set MeshPattern) := by rw [biscOnSet_smooth_four_four]

/-! ### 2. Forest-Like Permutations (`1324, (2143, {(2, 2)})`, Table 1 Row 2) -/

/-- Cover relation of the 2D dominance order on indices of `π`: `i < j`, `π.perm i < π.perm j`,
and no intermediate index `k` satisfies `i < k < j` and `π.perm i < π.perm k < π.perm j`. -/
def IsDominanceCover (π : FinPerm) (i j : Fin π.len) : Prop :=
  i < j ∧ π.perm i < π.perm j ∧
    ∀ k : Fin π.len, ¬ (i < k ∧ k < j ∧ π.perm i < π.perm k ∧ π.perm k < π.perm j)

/-- Definitional unfolding of `IsDominanceCover`. -/
theorem isDominanceCover_def (π : FinPerm) (i j : Fin π.len) :
    IsDominanceCover π i j ↔
      i < j ∧ π.perm i < π.perm j ∧
        ∀ k : Fin π.len, ¬ (i < k ∧ k < j ∧ π.perm i < π.perm k ∧ π.perm k < π.perm j) := Iff.rfl

/-- Undirected Hasse diagram of the 2D dominance poset of `π` on `Fin π.len`. -/
def dominanceHasseGraph (π : FinPerm) : SimpleGraph (Fin π.len) where
  Adj u v := IsDominanceCover π u v ∨ IsDominanceCover π v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ lt_irrefl _ h1.1) (fun h2 ↦ lt_irrefl _ h2.1)⟩

@[simp] theorem dominanceHasseGraph_adj {π : FinPerm} {u v : Fin π.len} :
    (dominanceHasseGraph π).Adj u v ↔ IsDominanceCover π u v ∨ IsDominanceCover π v u := Iff.rfl

/-- A finite permutation `π` is *forest-like* (Bousquet-Mélou & Butler 2007) when its dominance
Hasse diagram is acyclic. -/
def IsForestLikePerm (π : FinPerm) : Prop :=
  (dominanceHasseGraph π).IsAcyclic

/-- Definitional unfolding of `IsForestLikePerm`. -/
theorem isForestLikePerm_def (π : FinPerm) :
    IsForestLikePerm π ↔ (dominanceHasseGraph π).IsAcyclic := Iff.rfl

/-- The Bousquet-Mélou–Butler mesh pattern `(2143, {(2, 2)})`. -/
def forestLikeMesh2143 : MeshPattern := mkMesh perm2143 [(2, 2)]

/-- Two-element mesh basis `{1324, (2143, {(2, 2)})}` for forest-like permutations. -/
def forestLikeBasis : Finset MeshPattern := {classicalMesh perm1324, forestLikeMesh2143}

private lemma containsClassical_perm1324_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsClassical (ofPerm σ) perm1324 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        σ i₀ < σ i₂ ∧ σ i₂ < σ i₁ ∧ σ i₁ < σ i₃ := by
  rw [containsClassical_four_iff σ perm1324 rfl 0 2 1 3 (by decide) (by decide) (by decide)
    (by decide)]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, v 3, h⟩, fun ⟨i₀, i₁, i₂, i₃, h⟩ ↦
    ⟨fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃, h⟩⟩

private lemma containsMesh_forestLikeMesh2143_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsMesh (ofPerm σ) forestLikeMesh2143 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        σ i₁ < σ i₀ ∧ σ i₀ < σ i₃ ∧ σ i₃ < σ i₂ ∧
        ∀ z : Fin n, i₁ < z → z < i₂ → ¬ (σ i₀ < σ z ∧ σ z < σ i₃) := by
  rw [forestLikeMesh2143, containsMesh_mkMesh4_22_iff σ perm2143 rfl 1 0 3 2
    (by decide) (by decide) (by decide) (by decide) (fun _ ↦ by omega)]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, v 3, h⟩, fun ⟨i₀, i₁, i₂, i₃, h⟩ ↦
    ⟨fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃, h⟩⟩

private lemma walk_mem_support_append {V : Type*} {G : SimpleGraph V} {u v w x : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append]
  have hq : q.support = v :: q.support.tail := by cases q <;> rfl
  refine ⟨fun h ↦ h.imp_right fun ht ↦ hq ▸ List.mem_cons_of_mem v ht, fun h ↦ ?_⟩
  rcases h with hp | hqm
  · exact Or.inl hp
  · rcases List.mem_cons.mp (hq ▸ hqm) with rfl | ht
    · exact Or.inl p.end_mem_support
    · exact Or.inr ht

private lemma exists_inc_walk (π : FinPerm) {u v : Fin π.len} (huv : u < v)
    (hvuv : π.perm u < π.perm v) :
    ∃ p : (dominanceHasseGraph π).Walk u v,
      p.support.Pairwise (· < ·) ∧
        ∀ w ∈ p.support, u ≤ w ∧ w ≤ v ∧ π.perm u ≤ π.perm w ∧ π.perm w ≤ π.perm v := by
  suffices ∀ d : ℕ, ∀ u v : Fin π.len, v.val - u.val ≤ d → u < v → π.perm u < π.perm v →
      ∃ p : (dominanceHasseGraph π).Walk u v,
        p.support.Pairwise (· < ·) ∧
          ∀ w ∈ p.support, u ≤ w ∧ w ≤ v ∧ π.perm u ≤ π.perm w ∧ π.perm w ≤ π.perm v from
    this (v.val - u.val) u v le_rfl huv hvuv
  intro d; induction d with
  | zero => intro u v hd huv _; simp only [Fin.lt_def] at huv; omega
  | succ d ih =>
    intro u v hd huv hvuv
    by_cases hcov : IsDominanceCover π u v
    · have hadj : (dominanceHasseGraph π).Adj u v := Or.inl hcov
      refine ⟨SimpleGraph.Walk.cons hadj .nil, ?_, fun w hw ↦ ?_⟩
      · simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, huv]
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨le_rfl, huv.le, le_rfl, hvuv.le⟩
        · exact ⟨huv.le, le_rfl, hvuv.le, le_rfl⟩
    · simp only [isDominanceCover_def, huv, hvuv, true_and] at hcov; push Not at hcov
      rcases hcov with ⟨k, huk, hkv, hvuk, hvkv⟩
      obtain ⟨p₁, hpw₁, hb₁⟩ := ih u k (by simp only [Fin.lt_def] at huk hkv; omega) huk hvuk
      obtain ⟨p₂, hpw₂, hb₂⟩ := ih k v (by simp only [Fin.lt_def] at huk hkv; omega) hkv hvkv
      refine ⟨p₁.append p₂, ?_, fun w hw ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_append, List.pairwise_append]
        have hp₂_cons : p₂.support = k :: p₂.support.tail := by cases p₂ <;> rfl
        rw [hp₂_cons, List.pairwise_cons] at hpw₂
        exact ⟨hpw₁, hpw₂.2, fun x hx y hy ↦ (hb₁ x hx).2.1.trans_lt (hpw₂.1 y hy)⟩
      · rcases (walk_mem_support_append p₁ p₂).mp hw with hw₁ | hw₂
        · rcases hb₁ w hw₁ with ⟨h1, h2, h3, h4⟩
          exact ⟨h1, h2.trans hkv.le, h3, h4.trans hvkv.le⟩
        · rcases hb₂ w hw₂ with ⟨h1, h2, h3, h4⟩
          exact ⟨huk.le.trans h1, h2, hvuk.le.trans h3, h4⟩

private lemma exists_adj_of_walk_pred {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {P : V → Prop} (hu : P u) (hv : ¬ P v) :
    ∃ x y : V, x ∈ p.support ∧ y ∈ p.support ∧ G.Adj x y ∧ P x ∧ ¬ P y := by
  induction p with
  | nil => exact absurd hu hv
  | @cons _ b _ hadj q ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hxy, hPx, hPy⟩ := ih hb hv
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, hPx, hPy⟩
    · exact ⟨_, b, SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q), hadj, hu, hb⟩

private lemma mem_support_of_sym2_mem_edges {V : Type*} {G : SimpleGraph V} {u v x y : V}
    {p : G.Walk u v} (h : s(x, y) ∈ p.edges) : x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => simp at h
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq
    · exact ⟨SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)⟩
    · exact ⟨List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q),
        SimpleGraph.Walk.start_mem_support _⟩
    · exact ⟨List.mem_cons_of_mem a (ih hq).1, List.mem_cons_of_mem a (ih hq).2⟩

/-- Bousquet-Mélou & Butler (2007), Theorem 1: a finite permutation `π` is forest-like if and only
if `π` avoids `1324` and `(2143, {(2, 2)})`. -/
theorem isForestLikePerm_iff_avoidsMesh (π : FinPerm) :
    IsForestLikePerm π ↔
      AvoidsMesh π (classicalMesh perm1324) ∧ AvoidsMesh π forestLikeMesh2143 := by
  rw [isForestLikePerm_def, avoidsMesh_iff, avoidsMesh_iff, containsMesh_classicalMesh_iff]
  constructor
  · intro hAcyc
    refine ⟨fun hc1324 ↦ ?_, fun hc2143 ↦ ?_⟩
    · rw [← ofPerm_perm π, containsClassical_perm1324_iff] at hc1324
      rcases hc1324 with ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv02, hv21, hv13⟩
      obtain ⟨p₁, hpw₁, hb₁⟩ := exists_inc_walk π h01 (hv02.trans hv21)
      obtain ⟨p₂, hpw₂, hb₂⟩ := exists_inc_walk π (h12.trans h23) hv13
      obtain ⟨q₁, hqw₁, hqb₁⟩ := exists_inc_walk π (h01.trans h12) hv02
      obtain ⟨q₂, hqw₂, hqb₂⟩ := exists_inc_walk π h23 (hv21.trans hv13)
      let P := p₁.append p₂
      let Q := q₁.append q₂
      have hP_pw : P.support.Pairwise (· < ·) := by
        rw [SimpleGraph.Walk.support_append, List.pairwise_append]
        have hp₂_c : p₂.support = i₁ :: p₂.support.tail := by cases p₂ <;> rfl
        rw [hp₂_c, List.pairwise_cons] at hpw₂
        exact ⟨hpw₁, hpw₂.2, fun x hx y hy ↦ (hb₁ x hx).2.1.trans_lt (hpw₂.1 y hy)⟩
      have hQ_pw : Q.support.Pairwise (· < ·) := by
        rw [SimpleGraph.Walk.support_append, List.pairwise_append]
        have hq₂_c : q₂.support = i₂ :: q₂.support.tail := by cases q₂ <;> rfl
        rw [hq₂_c, List.pairwise_cons] at hqw₂
        exact ⟨hqw₁, hqw₂.2, fun x hx y hy ↦ (hqb₁ x hx).2.1.trans_lt (hqw₂.1 y hy)⟩
      have hPQ : P = Q := congrArg Subtype.val <|
        (hAcyc.subsingleton_path i₀ i₃).elim
          ⟨P, .mk' (hP_pw.imp ne_of_lt)⟩ ⟨Q, .mk' (hQ_pw.imp ne_of_lt)⟩
      have hi₁Q : i₁ ∈ Q.support := hPQ ▸ (walk_mem_support_append p₁ p₂).mpr
        (Or.inl p₁.end_mem_support)
      rcases (walk_mem_support_append q₁ q₂).mp hi₁Q with hq₁ | hq₂
      · exact not_lt_of_ge (hqb₁ i₁ hq₁).2.2.2 hv21
      · exact not_lt_of_ge (hqb₂ i₁ hq₂).1 h12
    · rw [← ofPerm_perm π, containsMesh_forestLikeMesh2143_iff] at hc2143
      rcases hc2143 with ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv10, hv03, hv32, hbox⟩
      obtain ⟨D, _, hbD⟩ := exists_inc_walk π (h01.trans (h12.trans h23)) hv03
      obtain ⟨x, y, hxD, hyD, hadj, hxle, hynle⟩ :=
        exists_adj_of_walk_pred D (P := (· ≤ i₁)) h01.le (not_le_of_gt (h12.trans h23))
      have hi₁y : i₁ < y := not_le.mp hynle
      have hxi₁ : x < i₁ := lt_of_le_of_ne hxle fun hEq ↦
        not_lt_of_ge (hbD x hxD).2.2.1 (hEq ▸ hv10)
      have hcov_xy : IsDominanceCover π x y :=
        hadj.resolve_right fun hc ↦ absurd hc.1 (not_lt_of_gt (hxi₁.trans hi₁y))
      have hi₂y : i₂ < y := by
        rcases lt_trichotomy y i₂ with hlt | rfl | hgt
        · have hy0 : π.perm i₀ < π.perm y := (hbD x hxD).2.2.1.trans_lt hcov_xy.2.1
          have hy3 : π.perm y < π.perm i₃ := lt_of_le_of_ne (hbD y hyD).2.2.2 fun hEq ↦
            (hlt.trans h23).ne (π.perm.injective hEq)
          exact absurd ⟨hy0, hy3⟩ (hbox y hi₁y hlt)
        · exact absurd hv32 (not_lt_of_ge (hbD y hyD).2.2.2)
        · exact hgt
      obtain ⟨P₁, _, hb₁⟩ :=
        exists_inc_walk π (hxi₁.trans h12) (hcov_xy.2.1.trans ((hbD y hyD).2.2.2.trans_lt hv32))
      obtain ⟨P₂, _, hb₂⟩ := exists_inc_walk π h12 (hv10.trans (hv03.trans hv32))
      obtain ⟨P₃, _, hb₃⟩ :=
        exists_inc_walk π hi₁y ((lt_of_lt_of_le hv10 (hbD x hxD).2.2.1).trans hcov_xy.2.1)
      let W := (P₁.append P₂.reverse).append P₃
      have hmem : s(x, y) ∈ W.edges :=
        (SimpleGraph.isBridge_iff_forall_walk_mem_edges.mp
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcyc hadj)) W
      simp only [W, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
        List.mem_append, List.mem_reverse] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact not_lt_of_ge (hb₁ y (mem_support_of_sym2_mem_edges h1).2).2.1 hi₂y
      · exact not_lt_of_ge (hb₂ y (mem_support_of_sym2_mem_edges h2).2).2.1 hi₂y
      · exact not_lt_of_ge (hb₃ x (mem_support_of_sym2_mem_edges h3).1).1 hxi₁
  · rintro ⟨hav1324, hav2143⟩
    by_contra hnot
    obtain ⟨v₀, c₀, hc₀⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
    obtain ⟨u, huS, humax⟩ := Finset.exists_max_image c₀.support.toFinset π.perm
      ⟨v₀, List.mem_toFinset.mpr c₀.start_mem_support⟩
    have hu : u ∈ c₀.support := List.mem_toFinset.mp huS
    have hc : (c₀.rotate u hu).IsCycle := hc₀.rotate hu
    have h3 : 3 ≤ (c₀.rotate u hu).length := hc.three_le_length
    generalize h_c : c₀.rotate u hu = c at hc h3
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ a _ hadj_ua t =>
      have ht_nd : t.support.Nodup := by simpa using hc.support_nodup
      cases h_tr : t.reverse with
      | nil => exact (dominanceHasseGraph π).ne_of_adj hadj_ua rfl
      | @cons _ b _ hadj_ub r =>
        have hur_nd : (u :: r.support).Nodup := by
          have hrev2 : t.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse]; exact List.nodup_reverse.mpr ht_nd
          rwa [h_tr, SimpleGraph.Walk.support_cons] at hrev2
        rcases List.nodup_cons.mp hur_nd with ⟨hu_not_r, hr_nd⟩
        have hr_len : 1 ≤ r.length := by
          have hlen_t : t.length = r.length + 1 := by
            rw [← SimpleGraph.Walk.length_reverse, h_tr, SimpleGraph.Walk.length_cons]
          rw [SimpleGraph.Walk.length_cons, hlen_t] at h3; omega
        have hab_ne : a ≠ b := fun hEq ↦ by
          subst hEq
          cases r with
          | nil => simp at hr_len
          | cons _ r₀ => exact (List.nodup_cons.mp hr_nd).1 r₀.end_mem_support
        have hr_lt_u : ∀ w ∈ r.support, π.perm w < π.perm u := fun w hw ↦ by
          have hw_t : w ∈ t.support := by
            have : w ∈ t.reverse.support := by rw [h_tr]; exact List.mem_cons_of_mem u hw
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          have hw_c₀ : w ∈ c₀.support := (c₀.mem_support_rotate_iff u hu).mp
            (by rw [h_c]; exact List.mem_cons_of_mem u hw_t)
          exact lt_of_le_of_ne (humax w (List.mem_toFinset.mpr hw_c₀)) fun hEq ↦
            hu_not_r (π.perm.injective hEq ▸ hw)
        have step_extract : ∀ (a' b' : Fin π.len) (q : (dominanceHasseGraph π).Walk a' b'),
            a' < b' → (dominanceHasseGraph π).Adj u a' → (dominanceHasseGraph π).Adj u b' →
            (∀ w ∈ q.support, π.perm w < π.perm u) → False := by
          intro a' b' q hab' hadj_a' hadj_b' hq_lt
          have hva'u : π.perm a' < π.perm u := hq_lt a' q.start_mem_support
          have hvb'u : π.perm b' < π.perm u := hq_lt b' q.end_mem_support
          have hcov_a' : IsDominanceCover π a' u :=
            hadj_a'.resolve_left fun h ↦ absurd h.2.1 (not_lt_of_gt hva'u)
          have hcov_b' : IsDominanceCover π b' u :=
            hadj_b'.resolve_left fun h ↦ absurd h.2.1 (not_lt_of_gt hvb'u)
          have hvba' : π.perm b' < π.perm a' := by
            rcases lt_trichotomy (π.perm b') (π.perm a') with hlt | hEq | hgt
            · exact hlt
            · exact absurd (π.perm.injective hEq) hab'.ne'
            · exact absurd ⟨hab', hcov_b'.1, hgt, hvb'u⟩ (hcov_a'.2.2 b')
          obtain ⟨v, w, hvq, hwq, hadj_vw, ⟨hvb', hvv⟩, hnw⟩ :=
            exists_adj_of_walk_pred q (P := fun z ↦ z < b' ∧ π.perm b' < π.perm z)
              ⟨hab', hvba'⟩ (fun h ↦ lt_irrefl b' h.1)
          have hvu : π.perm v < π.perm u := hq_lt v hvq
          have hwu : π.perm w < π.perm u := hq_lt w hwq
          rcases hadj_vw with hcov_vw | hcov_wv
          · have hvw_val : π.perm b' < π.perm w := hvv.trans hcov_vw.2.1
            have hb'w : b' < w := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnw ⟨hlt, hvw_val⟩)
              fun hEq ↦ absurd (hEq ▸ hvw_val) (lt_irrefl _)
            have huw : u < w := by
              rcases lt_trichotomy u w with hlt | rfl | hgt
              · exact hlt
              · exact absurd hwu (lt_irrefl _)
              · exact absurd ⟨hb'w, hgt, hvw_val, hwu⟩ (hcov_b'.2.2 w)
            exact hav2143 ((ofPerm_perm π) ▸ (containsMesh_forestLikeMesh2143_iff π.perm).mpr
              ⟨v, b', u, w, hvb', hcov_b'.1, huw, hvv, hcov_vw.2.1, hwu,
               fun z hzb' hzu ⟨hvz, hzw⟩ ↦
                 hcov_vw.2.2 z ⟨hvb'.trans hzb', hzu.trans huw, hvz, hzw⟩⟩)
          · have hwb' : w < b' := hcov_wv.1.trans hvb'
            have hvw_lt : π.perm w < π.perm b' := lt_of_le_of_ne
              (not_lt.mp fun hgt ↦ hnw ⟨hwb', hgt⟩) fun hEq ↦ hwb'.ne (π.perm.injective hEq)
            exact hav1324 ((ofPerm_perm π) ▸ (containsClassical_perm1324_iff π.perm).mpr
              ⟨w, v, b', u, hcov_wv.1, hvb', hcov_b'.1, hvw_lt, hvv, hvu⟩)
        rcases lt_trichotomy a b with hab | hEq | hba
        · exact step_extract a b r.reverse hab hadj_ua hadj_ub fun w hw ↦
            hr_lt_u w (by simpa [SimpleGraph.Walk.support_reverse] using hw)
        · exact absurd hEq hab_ne
        · exact step_extract b a r hba hadj_ub hadj_ua hr_lt_u

/-- Set-level equality of forest-like permutations with `avoidsSet forestLikeBasis`. -/
theorem forestLikeSet_eq_avoidsSet :
    {π : FinPerm | IsForestLikePerm π} = avoidsSet (forestLikeBasis : Set MeshPattern) := by
  ext π; simp only [Set.mem_ofPred_eq, forestLikeBasis, Finset.coe_insert, Finset.coe_singleton,
    mem_avoidsSet, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    isForestLikePerm_iff_avoidsMesh]

/-- `forestLikeBasis` is a minimal mesh-pattern basis for forest-like permutations. -/
theorem isMeshBasis_forestLikeBasis :
    IsMeshBasis (forestLikeBasis : Set MeshPattern) {π : FinPerm | IsForestLikePerm π} := by
  rw [forestLikeSet_eq_avoidsSet, forestLikeBasis, Finset.coe_insert, Finset.coe_singleton]
  exact isMeshBasis_pair (by decide) (by decide)

private def isForestLikePermBool (π : FinPerm) : Bool :=
  avoidsClassicalBool π perm1324 &&
    (List.finRange π.len).all fun i₀ ↦
      (List.finRange π.len).all fun i₁ ↦ !decide (i₀ < i₁) ||
        (List.finRange π.len).all fun i₂ ↦ !decide (i₁ < i₂) ||
          (List.finRange π.len).all fun i₃ ↦
            !decide (i₂ < i₃ ∧ π.perm i₁ < π.perm i₀ ∧
              π.perm i₀ < π.perm i₃ ∧ π.perm i₃ < π.perm i₂) ||
              (List.finRange π.len).any fun z ↦
                decide (i₁ < z ∧ z < i₂ ∧ π.perm i₀ < π.perm z ∧ π.perm z < π.perm i₃)

private lemma isForestLikePermBool_eq_true_iff (π : FinPerm) :
    isForestLikePermBool π = true ↔ IsForestLikePerm π := by
  have hc2143 := containsMesh_forestLikeMesh2143_iff π.perm; rw [ofPerm_perm] at hc2143
  rw [isForestLikePerm_iff_avoidsMesh, isForestLikePermBool, Bool.and_eq_true,
    avoidsClassicalBool_eq_true_iff, avoidsClassical_iff, avoidsMesh_iff, avoidsMesh_iff,
    containsMesh_classicalMesh_iff, hc2143]
  refine and_congr_right fun _ ↦ ?_
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, true_implies, true_and]
  constructor
  · rintro h ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv1, hv2, hv3, hbox⟩
    rcases ((h i₀ i₁).resolve_left (not_not.mpr h01) i₂).resolve_left (not_not.mpr h12) i₃ with
      hneg | ⟨z, hz1, hz2, hvz1, hvz2⟩
    · exact hneg ⟨h23, hv1, hv2, hv3⟩
    · exact hbox z hz1 hz2 ⟨hvz1, hvz2⟩
  · intro hno i₀ i₁
    by_cases h01 : i₀ < i₁
    · right; intro i₂; by_cases h12 : i₁ < i₂
      · right; intro i₃; by_cases h23 : i₂ < i₃ ∧ π.perm i₁ < π.perm i₀ ∧
            π.perm i₀ < π.perm i₃ ∧ π.perm i₃ < π.perm i₂
        · right; by_contra hnoz; push Not at hnoz
          exact hno ⟨i₀, i₁, i₂, i₃, h01, h12, h23.1, h23.2.1, h23.2.2.1, h23.2.2.2,
            fun z hz1 hz2 ⟨hvz1, hvz2⟩ ↦ not_lt_of_ge (hnoz z hz1 hz2 hvz1) hvz2⟩
        · exact Or.inl h23
      · exact Or.inl h12
    · exact Or.inl h01

/-- `BiSC` on forest-like permutations up to length `5` (`m = 4`) rediscovers `forestLikeBasis`. -/
theorem biscOnSet_forestLike_five_four :
    biscOnSet {π : FinPerm | IsForestLikePerm π} 5 4 = forestLikeBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset isForestLikePermBool_eq_true_iff, forestLikeBasis]
  exact toFinset_eq_pair_of_eq (by decide)

/-- Global recovery of forest-like permutations from `biscOnSet` at `(n, m) = (5, 4)`. -/
theorem forestLikeSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | IsForestLikePerm π} =
      avoidsSet (biscOnSet {π : FinPerm | IsForestLikePerm π} 5 4 : Set MeshPattern) := by
  rw [biscOnSet_forestLike_five_four, forestLikeSet_eq_avoidsSet]

/-! ### 3. Baxter Permutations (`(2413, {(2, 2)}), (3142, {(2, 2)})`, Table 1 Row 3) -/

/-- The first Baxter mesh pattern `(2413, {(2, 2)})`. -/
def baxterMesh2413 : MeshPattern := mkMesh (ofPatternPerm PatternPerm.perm2413) [(2, 2)]
/-- The second Baxter mesh pattern `(3142, {(2, 2)})`. -/
def baxterMesh3142 : MeshPattern := mkMesh (ofPatternPerm PatternPerm.perm3142) [(2, 2)]
/-- Two-element mesh basis `{(2413, {(2, 2)}), (3142, {(2, 2)})}` for Baxter permutations. -/
def baxterBasis : Finset MeshPattern := {baxterMesh2413, baxterMesh3142}

private lemma containsMesh_baxterMesh2413_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsMesh (ofPerm σ) baxterMesh2413 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        σ i₃ < σ i₁ ∧ σ i₁ < σ i₄ ∧ σ i₄ < σ i₂ ∧
        ∀ z : Fin n, i₂ < z → z < i₃ → ¬ (σ i₁ < σ z ∧ σ z < σ i₄) := by
  rw [baxterMesh2413, containsMesh_mkMesh4_22_iff σ (ofPatternPerm PatternPerm.perm2413) rfl
    2 0 3 1 (by decide) (by decide) (by decide) (by decide) (fun _ ↦ by omega)]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, v 3, h⟩, fun ⟨i₁, i₂, i₃, i₄, h⟩ ↦
    ⟨fun | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃ | ⟨3, _⟩ => i₄, h⟩⟩

private lemma containsMesh_baxterMesh3142_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsMesh (ofPerm σ) baxterMesh3142 ↔
      ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        σ i₂ < σ i₄ ∧ σ i₄ < σ i₁ ∧ σ i₁ < σ i₃ ∧
        ∀ z : Fin n, i₂ < z → z < i₃ → ¬ (σ i₄ < σ z ∧ σ z < σ i₁) := by
  rw [baxterMesh3142, containsMesh_mkMesh4_22_iff σ (ofPatternPerm PatternPerm.perm3142) rfl
    1 3 0 2 (by decide) (by decide) (by decide) (by decide) (fun _ ↦ by omega)]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, v 3, h⟩, fun ⟨i₁, i₂, i₃, i₄, h⟩ ↦
    ⟨fun | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃ | ⟨3, _⟩ => i₄, h⟩⟩

/-- Equivalence of middle-adjacent vincular avoidance of `2\underbracket{41}3` and mesh avoidance
of `(2413, {(2, 2)})`. -/
theorem avoidsVincularMid_perm2413_iff_avoidsMesh {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsVincularMid PatternPerm.perm2413 ↔ AvoidsMesh (ofPerm σ) baxterMesh2413 := by
  rw [Equiv.Perm.avoidsVincularMid_iff, avoidsMesh_iff]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (Equiv.Perm.containsVincularMid_perm2413_iff σ).mp h with
      ⟨i₁, i₂, i₃, i₄, h12, h23, h34, hv1, hv2, hv3⟩
    refine (containsMesh_baxterMesh2413_iff σ).mpr
      ⟨i₁, i₂, i₃, i₄, h12, Fin.lt_def.mpr (by omega), h34, hv1, hv2, hv3, fun z hz1 hz2 _ ↦ ?_⟩
    simp only [Fin.lt_def] at hz1 hz2; omega
  · rcases (containsMesh_baxterMesh2413_iff σ).mp h with ⟨i₁₀, i₂₀, i₃₀, i₄₀, h0⟩
    suffices ∀ d : ℕ, ∀ i₁ i₂ i₃ i₄ : Fin n, i₃.val - i₂.val ≤ d →
        (i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧ σ i₃ < σ i₁ ∧ σ i₁ < σ i₄ ∧ σ i₄ < σ i₂ ∧
          ∀ z : Fin n, i₂ < z → z < i₃ → ¬ (σ i₁ < σ z ∧ σ z < σ i₄)) →
        σ.ContainsVincularMid PatternPerm.perm2413 from
      this (i₃₀.val - i₂₀.val) i₁₀ i₂₀ i₃₀ i₄₀ le_rfl h0
    intro d; induction d with
    | zero => rintro i₁ i₂ i₃ _ hd ⟨_, h23, _⟩; simp only [Fin.lt_def] at h23; omega
    | succ d ih =>
      rintro i₁ i₂ i₃ i₄ hd ⟨h12, h23, h34, hv1, hv2, hv3, hbox⟩
      by_cases hadj : i₃.val = i₂.val + 1
      · exact (Equiv.Perm.containsVincularMid_perm2413_iff σ).mpr
          ⟨i₁, i₂, i₃, i₄, h12, hadj, h34, hv1, hv2, hv3⟩
      · have hlt : i₂.val + 1 < i₃.val := by simp only [Fin.lt_def] at h23; omega
        let z : Fin n := ⟨i₂.val + 1, hlt.trans i₃.isLt⟩
        have hzval : z.val = i₂.val + 1 := rfl
        have hi₂z : i₂ < z := Fin.lt_def.mpr (by omega)
        have hzi₃ : z < i₃ := Fin.lt_def.mpr hlt
        rcases lt_trichotomy (σ z) (σ i₁) with hzlt | hzEq | hzgt
        · exact ih i₁ i₂ z i₄ (by omega)
            ⟨h12, hi₂z, hzi₃.trans h34, hzlt, hv2, hv3,
              fun w hw1 hw2 ↦ hbox w hw1 (hw2.trans hzi₃)⟩
        · exact absurd (σ.injective hzEq) (h12.trans hi₂z).ne'
        · have hzgt4 : σ i₄ < σ z := by
            rcases lt_trichotomy (σ z) (σ i₄) with hlt4 | hEq4 | hgt4
            · exact absurd ⟨hzgt, hlt4⟩ (hbox z hi₂z hzi₃)
            · exact absurd (σ.injective hEq4) (hzi₃.trans h34).ne
            · exact hgt4
          exact ih i₁ z i₃ i₄ (by omega)
            ⟨h12.trans hi₂z, hzi₃, h34, hv1, hv2, hzgt4,
              fun w hw1 hw2 ↦ hbox w (hi₂z.trans hw1) hw2⟩

/-- Equivalence of middle-adjacent vincular avoidance of `3\underbracket{14}2` and mesh avoidance
of `(3142, {(2, 2)})`, deduced by value-complement duality from `2413`. -/
theorem avoidsVincularMid_perm3142_iff_avoidsMesh {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsVincularMid PatternPerm.perm3142 ↔ AvoidsMesh (ofPerm σ) baxterMesh3142 := by
  have h1 := avoidsVincularMid_perm2413_iff_avoidsMesh (Fin.revPerm * σ)
  rw [Equiv.Perm.avoidsVincularMid_revPerm_mul_iff, PatternPerm.complement_perm2413] at h1
  refine h1.trans (avoidsMesh_iff.trans (Iff.trans (not_congr ?_) avoidsMesh_iff.symm))
  rw [containsMesh_baxterMesh2413_iff, containsMesh_baxterMesh3142_iff]
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  refine exists₄_congr fun _ _ _ _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  simp only [and_comm, and_left_comm]

/-- All-`n` characterization of Baxter permutations as avoiders of `baxterBasis`. -/
theorem isBaxterPerm_iff_avoidsMesh {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.IsBaxterPerm ↔
      AvoidsMesh (ofPerm σ) baxterMesh2413 ∧ AvoidsMesh (ofPerm σ) baxterMesh3142 := by
  rw [Equiv.Perm.isBaxterPerm_iff, avoidsVincularMid_perm2413_iff_avoidsMesh,
    avoidsVincularMid_perm3142_iff_avoidsMesh]

/-- Set-level equality of Baxter permutations with `avoidsSet baxterBasis`. -/
theorem baxterSet_eq_avoidsSet :
    {π : FinPerm | π.perm.IsBaxterPerm} = avoidsSet (baxterBasis : Set MeshPattern) := by
  ext π; simp only [Set.mem_ofPred_eq, baxterBasis, Finset.coe_insert, Finset.coe_singleton,
    mem_avoidsSet, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    isBaxterPerm_iff_avoidsMesh, ofPerm_perm]

/-- `baxterBasis` is a minimal mesh-pattern basis for Baxter permutations. -/
theorem isMeshBasis_baxterBasis :
    IsMeshBasis (baxterBasis : Set MeshPattern) {π : FinPerm | π.perm.IsBaxterPerm} := by
  rw [baxterSet_eq_avoidsSet, baxterBasis, Finset.coe_insert, Finset.coe_singleton]
  exact isMeshBasis_pair (by decide) (by decide)

private def isBaxterPermBool (π : FinPerm) : Bool := decide π.perm.IsBaxterPerm
private lemma isBaxterPermBool_eq_true_iff (π : FinPerm) :
    isBaxterPermBool π = true ↔ π.perm.IsBaxterPerm := by simp [isBaxterPermBool]

/-- `BiSC` run on Baxter permutations up to length `5` with `m = 4` rediscovers `baxterBasis`. -/
theorem biscOnSet_baxter_five_four :
    biscOnSet {π : FinPerm | π.perm.IsBaxterPerm} 5 4 = baxterBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset isBaxterPermBool_eq_true_iff, baxterBasis]
  exact toFinset_eq_pair_of_eq (by decide)

/-- Global recovery of Baxter permutations by `biscOnSet` at `(n, m) = (5, 4)`. -/
theorem baxterSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | π.perm.IsBaxterPerm} =
      avoidsSet (biscOnSet {π : FinPerm | π.perm.IsBaxterPerm} 5 4 : Set MeshPattern) := by
  rw [biscOnSet_baxter_five_four, baxterSet_eq_avoidsSet]

/-! ### 4. Knuth `1`-Stack-Sortable Permutations (`231`, Table 1 Row 4) -/

/-- All-`n` bridge between Knuth `1`-stack-sortability and avoidance of `classicalMesh perm231`. -/
theorem isStackSortable_one_iff_avoidsMesh {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.IsStackSortable 1 ↔ AvoidsMesh (ofPerm σ) (classicalMesh perm231) := by
  have hp231 : perm231.toPatternPerm (by decide) = PatternPerm.perm231 := by decide
  rw [Equiv.Perm.isStackSortable_one_iff_avoidsPattern_perm231, Equiv.Perm.avoidsPattern_iff,
    avoidsMesh_iff, containsMesh_classicalMesh_iff,
    containsClassical_iff_containsPattern (ofPerm σ) (by decide : 0 < perm231.len),
    perm_ofPerm, hp231]; rfl

/-- Exact equality of `1`-stack-sortable permutations with `avoidsSet {classicalMesh perm231}`. -/
theorem stackSortableSet_eq_avoidsSet :
    {π : FinPerm | π.perm.IsStackSortable 1} = avoidsSet {classicalMesh perm231} := by
  ext π; simpa [mem_avoidsSet] using isStackSortable_one_iff_avoidsMesh π.perm

/-- `{classicalMesh perm231}` is a minimal mesh-pattern basis for `1`-stack-sortable
permutations. -/
theorem isMeshBasis_stackSortable :
    IsMeshBasis ({classicalMesh perm231} : Set MeshPattern)
      {π : FinPerm | π.perm.IsStackSortable 1} := by
  rw [stackSortableSet_eq_avoidsSet]; exact isMeshBasis_singleton

/-- `BiSC` run on `1`-stack-sortable permutations up to length `3` with `m = 3` rediscovers
`{classicalMesh perm231}`. -/
theorem biscOnSet_stackSortable_three :
    biscOnSet {π : FinPerm | π.perm.IsStackSortable 1} 3 3 = {classicalMesh perm231} := by
  have hP : ∀ π : FinPerm, avoidsClassicalBool π perm231 = true ↔ π.perm.IsStackSortable 1 :=
    fun π ↦ by rw [avoidsClassicalBool_eq_true_iff, isStackSortable_one_iff_avoidsMesh,
      ofPerm_perm, avoidsMesh_iff, containsMesh_classicalMesh_iff, avoidsClassical_iff]
  rw [biscOnSet_eq_biscPredList_toFinset hP]
  exact toFinset_eq_singleton_of_eq (by decide)

/-- Global recovery of `1`-stack-sortable permutations by `biscOnSet` at `(n, m) = (3, 3)`. -/
theorem stackSortableSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | π.perm.IsStackSortable 1} =
      avoidsSet (biscOnSet {π : FinPerm | π.perm.IsStackSortable 1} 3 3 : Set MeshPattern) := by
  rw [biscOnSet_stackSortable_three, Finset.coe_singleton, stackSortableSet_eq_avoidsSet]

/-! ### 5. West-`2`-Stack-Sortable Permutations (`2341, (3241, {(1, 4)})`, Table 1 Row 5) -/

/-- West's two-element mesh basis `{2341, (3241, {(1, 4)})}` (`\label{tab:props}`, row 5). -/
def westBasis : Finset MeshPattern := {classicalMesh perm2341, westMesh3241}

private lemma containsClassical_perm2341_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsClassical (ofPerm σ) perm2341 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        σ i₃ < σ i₀ ∧ σ i₀ < σ i₁ ∧ σ i₁ < σ i₂ := by
  rw [containsClassical_four_iff σ perm2341 rfl 3 0 1 2 (by decide) (by decide) (by decide)
    (by decide)]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, v 3, h⟩, fun ⟨i₀, i₁, i₂, i₃, h⟩ ↦
    ⟨fun | ⟨0, _⟩ => i₀ | ⟨1, _⟩ => i₁ | ⟨2, _⟩ => i₂ | ⟨3, _⟩ => i₃, h⟩⟩

private lemma fin_sum4_eq_one_iff {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hxb : b ≠ x) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) = 1 ↔ a < x ∧ x < b := by
  rw [fin_sum4_val_of_lt hab hbc hcd]
  refine ⟨fun h ↦ by split_ifs at h <;> omega, fun ⟨hax, hxb'⟩ ↦ ?_⟩
  simp [not_lt_of_gt ((hxb'.trans hbc).trans hcd), not_lt_of_gt (hxb'.trans hbc),
    not_lt_of_gt hxb', hax]

private lemma fin_sum4_eq_four_iff {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) +
      (if c < x then 1 else 0) + (if d < x then 1 else 0) = 4 ↔ d < x := by
  rw [fin_sum4_val_of_lt hab hbc hcd]; split_ifs with hd <;> simp [hd]

private lemma containsMesh_westMesh3241_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ContainsMesh (ofPerm σ) westMesh3241 ↔
      ∃ i₀ i₁ i₂ i₃ : Fin n, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        σ i₃ < σ i₁ ∧ σ i₁ < σ i₀ ∧ σ i₀ < σ i₂ ∧
        ∀ z : Fin n, i₀ < z → z < i₁ → ¬ (σ i₂ < σ z) := by
  have hwest : westMesh3241 = mkMesh perm3241 [(1, 4)] := rfl
  rw [hwest, containsMesh_def]
  change (∃ e : Fin 4 ↪o Fin n, IsMeshOccurrence (ofPerm σ) (mkMesh perm3241 [(1, 4)]) e) ↔ _
  have hbox14 : ∀ (e : Fin 4 ↪o Fin n), σ (e 3) < σ (e 1) → σ (e 1) < σ (e 0) →
      σ (e 0) < σ (e 2) → ∀ {z : Fin n}, (∀ r : Fin 4, e r ≠ z) →
      (((gridBox (ofPerm σ) e z).1.val = 1 ∧ (gridBox (ofPerm σ) e z).2.val = 4) ↔
        e 0 < z ∧ z < e 1 ∧ σ (e 2) < σ z) := by
    intro e hv31 hv10 hv02 z hz
    have hfst : (gridBox (ofPerm σ) e z).1.val = 1 ↔ e 0 < z ∧ z < e 1 := by
      change (Finset.univ.filter (fun r : Fin 4 ↦ e r < z)).card = 1 ↔ _
      rw [card_fin4_filter]
      exact fin_sum4_eq_one_iff (e.strictMono (by decide : (0 : Fin 4) < 1))
        (e.strictMono (by decide : (1 : Fin 4) < 2)) (e.strictMono (by decide : (2 : Fin 4) < 3))
        (hz 1)
    have hsnd : (gridBox (ofPerm σ) e z).2.val = 4 ↔ σ (e 2) < σ z := by
      change (Finset.univ.filter (fun r : Fin 4 ↦ σ (e r) < σ z)).card = 4 ↔ _
      rw [card_fin4_filter,
        show (if σ (e 0) < σ z then 1 else 0) + (if σ (e 1) < σ z then 1 else 0) +
            (if σ (e 2) < σ z then 1 else 0) + (if σ (e 3) < σ z then 1 else 0) =
          (if σ (e 3) < σ z then 1 else 0) + (if σ (e 1) < σ z then 1 else 0) +
            (if σ (e 0) < σ z then 1 else 0) + (if σ (e 2) < σ z then 1 else 0) by omega]
      exact fin_sum4_eq_four_iff hv31 hv10 hv02
    rw [hfst, hsnd, and_assoc]
  constructor
  · rintro ⟨e, hocc_def⟩
    rcases (isMeshOccurrence_def (ofPerm σ) (mkMesh perm3241 [(1, 4)]) e).mp hocc_def with
      ⟨hsub, hocc⟩
    rcases (subpermAt_eq_of_len_four_iff σ perm3241 rfl 3 1 0 2 (by decide) (by decide) (by decide)
      (by decide) e).mp hsub with ⟨hv31, hv10, hv02⟩
    refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide : (0 : Fin 4) < 1),
      e.strictMono (by decide : (1 : Fin 4) < 2), e.strictMono (by decide : (2 : Fin 4) < 3),
      hv31, hv10, hv02, fun z hz0 hz1 hvz ↦ ?_⟩
    have hz : ∀ r : Fin 4, e r ≠ z := fun r ↦ by
      fin_cases r
      · exact hz0.ne
      · exact hz1.ne'
      · exact (hz1.trans (e.strictMono (by decide : (1 : Fin 4) < 2))).ne'
      · exact (hz1.trans ((e.strictMono (by decide : (1 : Fin 4) < 2)).trans
          (e.strictMono (by decide : (2 : Fin 4) < 3)))).ne'
    have h14 := (hbox14 e hv31 hv10 hv02 hz).mpr ⟨hz0, hz1, hvz⟩
    exact hocc z hz ((mem_shading_mkMesh (p := perm3241) (boxes := [(1, 4)])).mpr
      (List.mem_singleton.mpr (Prod.ext h14.1 h14.2)))
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv10, hv02, hforb⟩
    let e : Fin 4 ↪o Fin n := embQuad h01 h12 h23
    have hsub : (ofPerm σ).subpermAt e = perm3241 :=
      (subpermAt_eq_of_len_four_iff σ perm3241 rfl 3 1 0 2 (by decide) (by decide) (by decide)
        (by decide) e).mpr ⟨hv31, hv10, hv02⟩
    refine ⟨e, (isMeshOccurrence_def (ofPerm σ) (mkMesh perm3241 [(1, 4)]) e).mpr
      ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
    have h14 := (mem_shading_mkMesh (p := perm3241) (boxes := [(1, 4)])).mp hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at h14
    rcases (hbox14 e hv31 hv10 hv02 hz).mp h14 with ⟨hz0, hz1, hvz⟩
    exact hforb z hz0 hz1 hvz

private lemma idxOf_append_left_of_mem {α : Type*} [DecidableEq α] {A B : List α} {x : α}
    (hx : x ∈ A) : (A ++ B).idxOf x = A.idxOf x := by
  induction A with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hax : a = x
    · simp [hax]
    · simp [hax, ih (List.mem_of_ne_of_mem (Ne.symm hax) hx)]

private lemma idxOf_append_right_of_notMem {α : Type*} [DecidableEq α] {A B : List α} {x : α}
    (hx : x ∉ A) : (A ++ B).idxOf x = A.length + B.idxOf x := by
  induction A with
  | nil => simp
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hx
    simp [List.cons_append, Ne.symm hx.1, ih hx.2]; omega

private lemma idxOf_stackSort_lt_iff {α : Type*} [LinearOrder α] {w : List α} (hw : w.Nodup)
    {p q : ℕ} (hpq : p < q) (hq : q < w.length) :
    w.stackSort.idxOf w[p] < w.stackSort.idxOf w[q] ↔
      ∃ (u : ℕ) (hu : u < w.length), p < u ∧ u ≤ q ∧ w[p] < w[u] := by
  suffices ∀ n : ℕ, ∀ w : List α, w.length ≤ n → w.Nodup →
      ∀ {p q : ℕ} (hpq : p < q) (hq : q < w.length),
        w.stackSort.idxOf (w[p]'(hpq.trans hq)) < w.stackSort.idxOf (w[q]'hq) ↔
          ∃ (u : ℕ) (hu : u < w.length), p < u ∧ u ≤ q ∧ w[p]'(hpq.trans hq) < w[u]'hu from
    this w.length w le_rfl hw hpq hq
  intro n; induction n with
  | zero => intro w hlen _ _ _ _ hq; omega
  | succ n ih =>
    intro w hlen hw p q hpq hq
    have hne : w ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hq)
    obtain ⟨L, m, R, hs⟩ := List.splitMax_ne_nil hne
    have hcat : L ++ m :: R = w := List.splitMax_append_eq hs
    have hLlt : ∀ x ∈ L, x < m := fun _ hx ↦ List.splitMax_left_lt hs hx
    have hRlt : ∀ x ∈ R, x < m := fun _ hx ↦ List.splitMax_right_lt_of_nodup hw hs hx
    have hLlen : L.length < w.length := List.splitMax_left_length_lt hs
    have hRlen : R.length < w.length := List.splitMax_right_length_lt hs
    have hcat_nd : (L ++ m :: R).Nodup := hcat.symm ▸ hw
    have hL_nd : L.Nodup := (List.nodup_append.mp hcat_nd).1
    have hR_nd : R.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hcat_nd).2.1).2
    have hdisj_LR : ∀ x ∈ L.stackSort, x ∉ R.stackSort := fun x hx hxR ↦
      (List.nodup_append.mp hcat_nd).2.2 x (List.mem_stackSort.mp hx) x
        (List.mem_cons_of_mem m (List.mem_stackSort.mp hxR)) rfl
    have hm_notL : m ∉ L.stackSort := fun hm ↦ lt_irrefl m (hLlt m (List.mem_stackSort.mp hm))
    have hm_notR : m ∉ R.stackSort := fun hm ↦ lt_irrefl m (hRlt m (List.mem_stackSort.mp hm))
    have hss : w.stackSort = (L.stackSort ++ R.stackSort) ++ [m] := List.stackSort_eq_of_splitMax hs
    have get_L : ∀ (i : ℕ) (hi : i < L.length), w[i]'(hi.trans hLlen) = L[i] := fun i hi ↦ by
      subst hcat; exact List.getElem_append_left hi
    have get_m : w[L.length]'hLlen = m := by subst hcat; simp
    have get_R : ∀ (i : ℕ) (hi : i < R.length),
        w[L.length + 1 + i]'(by subst hcat; simp; omega) = R[i] := fun i hi ↦ by
      subst hcat
      rw [List.getElem_append_right (show L.length ≤ L.length + 1 + i by omega)]
      simp [show L.length + 1 + i - L.length = i + 1 by omega]
    rcases lt_trichotomy q L.length with hqL | rfl | hqR
    · have hpL : p < L.length := hpq.trans hqL
      have hp_mem : L[p] ∈ L.stackSort := List.mem_stackSort.mpr (List.getElem_mem hpL)
      have hq_mem : L[q] ∈ L.stackSort := List.mem_stackSort.mpr (List.getElem_mem hqL)
      rw [get_L p hpL, get_L q hqL, hss,
        idxOf_append_left_of_mem (List.mem_append_left _ hp_mem), idxOf_append_left_of_mem hp_mem,
        idxOf_append_left_of_mem (List.mem_append_left _ hq_mem), idxOf_append_left_of_mem hq_mem,
        ih L (by omega) hL_nd hpq hqL]
      exact ⟨fun ⟨u, huL, hpu, huq, hlt⟩ ↦ ⟨u, huL.trans hLlen, hpu, huq, by rwa [get_L u huL]⟩,
        fun ⟨u, _, hpu, huq, hlt⟩ ↦
          ⟨u, huq.trans_lt hqL, hpu, huq, by rwa [← get_L u (huq.trans_lt hqL)]⟩⟩
    · have hp_mem : L[p] ∈ L.stackSort := List.mem_stackSort.mpr (List.getElem_mem hpq)
      rw [get_L p hpq, get_m, hss,
        idxOf_append_left_of_mem (List.mem_append_left _ hp_mem), idxOf_append_left_of_mem hp_mem,
        idxOf_append_right_of_notMem (fun hm ↦ (List.mem_append.mp hm).elim hm_notL hm_notR)]
      simp only [List.idxOf_cons_self, List.length_append, add_zero]
      exact iff_of_true ((List.idxOf_lt_length_iff.mpr hp_mem).trans_le (Nat.le_add_right _ _))
        ⟨L.length, hLlen, hpq, le_rfl, by rw [get_m]; exact hLlt _ (List.getElem_mem hpq)⟩
    · rcases lt_trichotomy p L.length with hpL | rfl | hpR
      · obtain ⟨q', rfl⟩ : ∃ q', q = L.length + 1 + q' := ⟨q - (L.length + 1), by omega⟩
        have hq' : q' < R.length := by subst hcat; simp at hq; omega
        have hp_mem : L[p] ∈ L.stackSort := List.mem_stackSort.mpr (List.getElem_mem hpL)
        have hq_mem : R[q'] ∈ R.stackSort := List.mem_stackSort.mpr (List.getElem_mem hq')
        rw [get_L p hpL, get_R q' hq', hss,
          idxOf_append_left_of_mem (List.mem_append_left _ hp_mem), idxOf_append_left_of_mem hp_mem,
          idxOf_append_left_of_mem (List.mem_append_right _ hq_mem),
          idxOf_append_right_of_notMem (fun h ↦ hdisj_LR _ h hq_mem)]
        exact iff_of_true ((List.idxOf_lt_length_iff.mpr hp_mem).trans_le (Nat.le_add_right _ _))
          ⟨L.length, hLlen, hpL, by omega, by rw [get_m]; exact hLlt _ (List.getElem_mem hpL)⟩
      · obtain ⟨q', rfl⟩ : ∃ q', q = L.length + 1 + q' := ⟨q - (L.length + 1), by omega⟩
        have hq' : q' < R.length := by subst hcat; simp at hq; omega
        have hq_mem : R[q'] ∈ R.stackSort := List.mem_stackSort.mpr (List.getElem_mem hq')
        rw [get_m, get_R q' hq', hss,
          idxOf_append_right_of_notMem (fun hm ↦ (List.mem_append.mp hm).elim hm_notL hm_notR),
          idxOf_append_left_of_mem (List.mem_append_right _ hq_mem),
          idxOf_append_right_of_notMem (fun h ↦ hdisj_LR _ h hq_mem)]
        simp only [List.idxOf_cons_self, List.length_append, add_zero]
        have := List.idxOf_lt_length_iff.mpr hq_mem
        refine iff_of_false (by omega) fun ⟨u, hu, hLu, _, hmu⟩ ↦ ?_
        obtain ⟨u', rfl⟩ : ∃ u', u = L.length + 1 + u' := ⟨u - (L.length + 1), by omega⟩
        have hu' : u' < R.length := by subst hcat; simp at hu; omega
        rw [get_R u' hu'] at hmu; exact not_lt_of_gt (hRlt _ (List.getElem_mem hu')) hmu
      · obtain ⟨p', rfl⟩ : ∃ p', p = L.length + 1 + p' := ⟨p - (L.length + 1), by omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = L.length + 1 + q' := ⟨q - (L.length + 1), by omega⟩
        have hq' : q' < R.length := by subst hcat; simp at hq; omega
        have hp'q' : p' < q' := by omega
        have hp_mem : R[p'] ∈ R.stackSort :=
          List.mem_stackSort.mpr (List.getElem_mem (hp'q'.trans hq'))
        have hq_mem : R[q'] ∈ R.stackSort := List.mem_stackSort.mpr (List.getElem_mem hq')
        rw [get_R p' (hp'q'.trans hq'), get_R q' hq', hss,
          idxOf_append_left_of_mem (List.mem_append_right _ hp_mem),
          idxOf_append_right_of_notMem (fun h ↦ hdisj_LR _ h hp_mem),
          idxOf_append_left_of_mem (List.mem_append_right _ hq_mem),
          idxOf_append_right_of_notMem (fun h ↦ hdisj_LR _ h hq_mem),
          Nat.add_lt_add_iff_left, ih R (by omega) hR_nd hp'q' hq']
        refine ⟨fun ⟨u', hu', hpu', hu'q', hlt⟩ ↦ ⟨L.length + 1 + u',
            by subst hcat; simp; omega, by omega, by omega, by rwa [get_R u' hu']⟩,
          fun ⟨u, hu, hpu, huq, hlt⟩ ↦ ?_⟩
        obtain ⟨u', rfl⟩ : ∃ u', u = L.length + 1 + u' := ⟨u - (L.length + 1), by omega⟩
        have hu' : u' < R.length := by subst hcat; simp at hu; omega
        exact ⟨u', hu', by omega, by omega, by rwa [← get_R u' hu']⟩

/-- West's theorem (1990): a permutation `σ : Equiv.Perm (Fin n)` is `2`-stack-sortable if and
only if `σ` avoids `2341` and `(3241, {(1, 4)})`. -/
theorem isStackSortable_two_iff_avoidsMesh {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.IsStackSortable 2 ↔
      AvoidsMesh (ofPerm σ) (classicalMesh perm2341) ∧ AvoidsMesh (ofPerm σ) westMesh3241 := by
  let w : List (Fin n) := (List.finRange n).map σ
  have hw_len : w.length = n := by simp [w]
  have hw_nd : w.Nodup := (List.nodup_finRange n).map σ.injective
  have hw_get : ∀ i : Fin n, w[i.val]'(i.isLt.trans_eq hw_len.symm) = σ i := fun i ↦ by simp [w]
  let s : List (Fin n) := w.stackSort
  have hs_nd : s.Nodup := List.nodup_stackSort hw_nd
  have hs_mem : ∀ x : Fin n, x ∈ s := fun x ↦
    List.mem_stackSort.mpr (List.mem_map.mpr ⟨σ.symm x, List.mem_finRange _, σ.apply_symm_apply x⟩)
  have hsort_iff : σ.IsStackSortable 2 ↔
      ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < s.length),
        ¬ (s[c] < s[a] ∧ s[a] < s[b]) := by
    rw [Equiv.Perm.isStackSortable_iff, Function.iterate_succ_apply', Function.iterate_one,
      Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231,
      ← Equiv.Perm.isStackSortable_one_iff_avoidsPattern_perm231,
      Equiv.Perm.isStackSortable_iff, Function.iterate_one,
      ← Equiv.Perm.strictMono_stackSort_iff_eq_one]
    have hmap2 : (List.finRange n).map σ.stackSort.stackSort = s.stackSort := by
      rw [Equiv.Perm.map_finRange_stackSort, Equiv.Perm.map_finRange_stackSort]
    have hsm_iff : StrictMono σ.stackSort.stackSort ↔ s.stackSort.Pairwise (· < ·) := by
      rw [← hmap2, List.pairwise_iff_getElem]
      refine ⟨fun h i j hi hj hij ↦ ?_, fun h i j hij ↦ by
        simpa using h i.val j.val (by simp) (by simp) hij⟩
      simp only [List.length_map, List.length_finRange] at hi hj
      simpa using h (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij)
    rw [hsm_iff, List.pairwise_lt_stackSort_iff hs_nd]
  have pair_lt : ∀ {i j : Fin n}, i < j →
      (s.idxOf (σ i) < s.idxOf (σ j) ↔ ∃ u : Fin n, i < u ∧ u ≤ j ∧ σ i < σ u) := by
    intro i j hij
    have h1 := idxOf_stackSort_lt_iff hw_nd (p := i.val) (q := j.val) hij
      (j.isLt.trans_eq hw_len.symm)
    simp only [hw_get, hw_len] at h1
    exact h1.trans ⟨fun ⟨u, hu, hiu, huj, hlt⟩ ↦
        ⟨⟨u, hu⟩, hiu, huj, by rw [← hw_get ⟨u, hu⟩]; exact hlt⟩,
      fun ⟨u, hiu, huj, hlt⟩ ↦ ⟨u.val, u.isLt, hiu, huj, by rw [hw_get u]; exact hlt⟩⟩
  have has2341_to_231 : ContainsClassical (ofPerm σ) perm2341 →
      ∃ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < s.length),
        s[c] < s[a]'(hab.trans (hbc.trans hc)) ∧
          s[a]'(hab.trans (hbc.trans hc)) < s[b]'(hbc.trans hc) := by
    rintro hc2341
    rcases (containsClassical_perm2341_iff σ).mp hc2341 with
      ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv30, hv01, hv12⟩
    have hab : s.idxOf (σ i₀) < s.idxOf (σ i₁) := (pair_lt h01).mpr ⟨i₁, h01, le_rfl, hv01⟩
    have hbc : s.idxOf (σ i₁) < s.idxOf (σ i₃) :=
      (pair_lt (h12.trans h23)).mpr ⟨i₂, h12, h23.le, hv12⟩
    have hc_lt : s.idxOf (σ i₃) < s.length := List.idxOf_lt_length_iff.mpr (hs_mem (σ i₃))
    refine ⟨s.idxOf (σ i₀), s.idxOf (σ i₁), s.idxOf (σ i₃), hab, hbc, hc_lt, ?_, ?_⟩ <;>
      simp [List.getElem_idxOf, hv30, hv01]
  rw [hsort_iff, avoidsMesh_iff, avoidsMesh_iff, containsMesh_classicalMesh_iff]
  constructor
  · intro hno231
    refine ⟨fun hc2341 ↦ ?_, fun hc3241 ↦ ?_⟩
    · rcases has2341_to_231 hc2341 with ⟨a, b, c, hab, hbc, hc, h1, h2⟩
      exact hno231 a b c hab hbc hc ⟨h1, h2⟩
    · rcases (containsMesh_westMesh3241_iff σ).mp hc3241 with
        ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv31, hv10, hv02, hbox⟩
      by_cases hex : ∃ u : Fin n, i₀ < u ∧ u < i₁ ∧ σ i₀ < σ u
      · rcases hex with ⟨u, hu0, hu1, hvu0⟩
        have hvu2 : σ u < σ i₂ := lt_of_le_of_ne (not_lt.mp (hbox u hu0 hu1))
          fun hEq ↦ (hu1.trans h12).ne (σ.injective hEq)
        rcases has2341_to_231 ((containsClassical_perm2341_iff σ).mpr
          ⟨i₀, u, i₂, i₃, hu0, hu1.trans h12, h23, hv31.trans hv10, hvu0, hvu2⟩) with
          ⟨a, b, c, hab, hbc, hc, h1, h2⟩
        exact hno231 a b c hab hbc hc ⟨h1, h2⟩
      · have hnot01 : ¬ s.idxOf (σ i₀) < s.idxOf (σ i₁) := by
          rw [pair_lt h01]; rintro ⟨u, hu0, hu1, hvu⟩
          rcases lt_or_eq_of_le hu1 with hlt | rfl
          · exact hex ⟨u, hu0, hlt, hvu⟩
          · exact absurd hvu (not_lt_of_gt hv10)
        have hne01 : s.idxOf (σ i₁) ≠ s.idxOf (σ i₀) := fun hEq ↦ h01.ne' <| σ.injective <| by
          have := congrArg (fun k ↦ s[k]?) hEq
          simpa [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr (hs_mem _)),
            List.getElem_idxOf] using this
        have hab : s.idxOf (σ i₁) < s.idxOf (σ i₀) := lt_of_le_of_ne (not_lt.mp hnot01) hne01
        have hbc : s.idxOf (σ i₀) < s.idxOf (σ i₃) :=
          (pair_lt (h01.trans (h12.trans h23))).mpr ⟨i₂, h01.trans h12, h23.le, hv02⟩
        have hc_lt : s.idxOf (σ i₃) < s.length := List.idxOf_lt_length_iff.mpr (hs_mem (σ i₃))
        refine hno231 (s.idxOf (σ i₁)) (s.idxOf (σ i₀)) (s.idxOf (σ i₃)) hab hbc hc_lt ⟨?_, ?_⟩ <;>
          simp [List.getElem_idxOf, hv31, hv10]
  · rintro ⟨hav2341, hav3241⟩ a b c hab hbc hc ⟨hca, hab_val⟩
    let ix : Fin n := σ.symm (s[a]'(hab.trans (hbc.trans hc)))
    let iy : Fin n := σ.symm (s[b]'(hbc.trans hc)); let iz : Fin n := σ.symm (s[c]'hc)
    have hx : σ ix = s[a]'(hab.trans (hbc.trans hc)) := σ.apply_symm_apply _
    have hy : σ iy = s[b]'(hbc.trans hc) := σ.apply_symm_apply _
    have hz : σ iz = s[c]'hc := σ.apply_symm_apply _
    have hzx : σ iz < σ ix := by simpa [hx, hz] using hca
    have hxy : σ ix < σ iy := by simpa [hx, hy] using hab_val
    have hidx_x : s.idxOf (σ ix) = a := by rw [hx]; exact hs_nd.idxOf_getElem a _
    have hidx_y : s.idxOf (σ iy) = b := by rw [hy]; exact hs_nd.idxOf_getElem b _
    have hidx_z : s.idxOf (σ iz) = c := by rw [hz]; exact hs_nd.idxOf_getElem c _
    have hiy_iz : iy < iz := by
      rcases lt_trichotomy iy iz with hlt | hEq | hgt
      · exact hlt
      · exact absurd (hEq ▸ hzx.trans hxy) (lt_irrefl _)
      · have := (pair_lt hgt).mpr ⟨iy, hgt, le_rfl, hzx.trans hxy⟩; omega
    obtain ⟨m, hym, hmiz, hvym⟩ := (pair_lt hiy_iz).mp (by omega)
    have hm_lt_z : m < iz := lt_of_le_of_ne hmiz fun hEq ↦
      not_lt_of_gt (hzx.trans hxy) (hEq ▸ hvym)
    rcases lt_trichotomy ix iy with hxy_pos | hEq | hyx_pos
    · exact hav2341 ((containsClassical_perm2341_iff σ).mpr
        ⟨ix, iy, m, iz, hxy_pos, hym, hm_lt_z, hzx, hxy, hvym⟩)
    · exact absurd (hEq ▸ hxy) (lt_irrefl _)
    · have hnot_yx : ¬ s.idxOf (σ iy) < s.idxOf (σ ix) := by omega
      have hno_u : ∀ u : Fin n, iy < u → u ≤ ix → ¬ (σ iy < σ u) := fun u h1 h2 hlt ↦
        hnot_yx ((pair_lt hyx_pos).mpr ⟨u, h1, h2, hlt⟩)
      have hix_m : ix < m := not_le.mp fun hmle ↦ hno_u m hym hmle hvym
      exact hav3241 ((containsMesh_westMesh3241_iff σ).mpr
        ⟨iy, ix, m, iz, hyx_pos, hix_m, hm_lt_z, hzx, hxy, hvym,
         fun z hzy hzx_pos hvz ↦ hno_u z hzy hzx_pos.le (hvym.trans hvz)⟩)

/-- Set-level equality of West-`2`-stack-sortable permutations with `avoidsSet westBasis`. -/
theorem westStackSortableSet_eq_avoidsSet :
    {π : FinPerm | π.perm.IsStackSortable 2} = avoidsSet (westBasis : Set MeshPattern) := by
  ext π; simp only [Set.mem_ofPred_eq, westBasis, Finset.coe_insert, Finset.coe_singleton,
    mem_avoidsSet, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    isStackSortable_two_iff_avoidsMesh, ofPerm_perm]

/-- `westBasis` is a minimal mesh-pattern basis for West-`2`-stack-sortable permutations. -/
theorem isMeshBasis_westBasis :
    IsMeshBasis (westBasis : Set MeshPattern) {π : FinPerm | π.perm.IsStackSortable 2} := by
  rw [westStackSortableSet_eq_avoidsSet, westBasis, Finset.coe_insert, Finset.coe_singleton]
  exact isMeshBasis_pair (by decide) (by decide)

private def isWestStackSortableBool (π : FinPerm) : Bool := decide (π.perm.IsStackSortable 2)
private lemma isWestStackSortableBool_eq_true_iff (π : FinPerm) :
    isWestStackSortableBool π = true ↔ π.perm.IsStackSortable 2 := by simp [isWestStackSortableBool]

/-- `BiSC` run on West-`2`-stack-sortable permutations up to length `5` with `m = 4` rediscovers
`westBasis = {2341, (3241, {(1, 4)})}`. -/
theorem biscOnSet_west_five_four :
    biscOnSet {π : FinPerm | π.perm.IsStackSortable 2} 5 4 = westBasis := by
  rw [biscOnSet_eq_biscPredList_toFinset isWestStackSortableBool_eq_true_iff, westBasis]
  exact toFinset_eq_pair_of_eq (by decide)

/-- Global recovery of West-`2`-stack-sortable permutations from `biscOnSet` at
`(n, m) = (5, 4)`. -/
theorem westStackSortableSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | π.perm.IsStackSortable 2} =
      avoidsSet (biscOnSet {π : FinPerm | π.perm.IsStackSortable 2} 5 4 : Set MeshPattern) := by
  rw [biscOnSet_west_five_four, westStackSortableSet_eq_avoidsSet]

/-! ### 6. Sundaram Simsun Permutations (`(321, {(1, 0), (1, 1), (2, 2)})`, Table 1 Row 6) -/

/-- The subword of `π` (as 0-based values in `ℕ`) retaining only entries `< k`. -/
def restrictValuesLt (π : FinPerm) (k : ℕ) : List ℕ :=
  ((List.finRange π.len).map fun i ↦ (π.perm i).val).filter (natLtBool · k)

/-- A word `w : List ℕ` has a *double descent* when three consecutive entries strictly decrease. -/
def HasDoubleDescent (w : List ℕ) : Prop :=
  ∃ (j : ℕ) (h : j + 2 < w.length),
    w[j + 2]'h < w[j + 1]'(by omega) ∧ w[j + 1]'(by omega) < w[j]'(by omega)

/-- Definitional unfolding of `HasDoubleDescent`. -/
theorem hasDoubleDescent_def (w : List ℕ) :
    HasDoubleDescent w ↔
      ∃ (j : ℕ) (h : j + 2 < w.length),
        w[j + 2]'h < w[j + 1]'(by omega) ∧ w[j + 1]'(by omega) < w[j]'(by omega) := Iff.rfl

/-- Fast boolean double-descent checker on `List ℕ` using `natLtBool`. -/
def hasDoubleDescentBool : List ℕ → Bool
  | a :: b :: c :: rest => (natLtBool c b && natLtBool b a) || hasDoubleDescentBool (b :: c :: rest)
  | _ => false

/-- Equivalence of `hasDoubleDescentBool` with `HasDoubleDescent`. -/
theorem hasDoubleDescentBool_eq_true_iff :
    ∀ w : List ℕ, hasDoubleDescentBool w = true ↔ HasDoubleDescent w
  | [] | [_] => by simp [hasDoubleDescentBool, HasDoubleDescent]
  | [_, _] => by
    simp only [hasDoubleDescentBool, Bool.false_eq_true, HasDoubleDescent, List.length_cons,
      List.length_nil, false_iff]; rintro ⟨j, h, _⟩; omega
  | a :: b :: c :: rest => by
    simp only [hasDoubleDescentBool, Bool.or_eq_true, Bool.and_eq_true, natLtBool_eq_true_iff,
      hasDoubleDescentBool_eq_true_iff (b :: c :: rest)]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp, h0⟩)
        (fun ⟨j, hj, hlt⟩ ↦ ⟨j + 1, by simp at hj ⊢; omega, hlt⟩),
      fun ⟨j, hj, hlt⟩ ↦ by cases j with
        | zero => exact Or.inl hlt
        | succ j' => exact Or.inr ⟨j', by simp at hj ⊢; omega, hlt⟩⟩

instance instDecidablePredHasDoubleDescent : DecidablePred HasDoubleDescent := fun w ↦
  decidable_of_iff (hasDoubleDescentBool w = true) (hasDoubleDescentBool_eq_true_iff w)

/-- A finite permutation `π` is *simsun* when restricting `π` to its `k` smallest entries never
produces a double descent. -/
def IsSimsunPerm (π : FinPerm) : Prop := ∀ k : ℕ, ¬ HasDoubleDescent (restrictValuesLt π k)
/-- Definitional unfolding of `IsSimsunPerm`. -/
theorem isSimsunPerm_def (π : FinPerm) :
    IsSimsunPerm π ↔ ∀ k : ℕ, ¬ HasDoubleDescent (restrictValuesLt π k) := Iff.rfl

@[simp, grind =] theorem isSimsunPerm_iff_le_len (π : FinPerm) :
    IsSimsunPerm π ↔ ∀ k ≤ π.len, ¬ HasDoubleDescent (restrictValuesLt π k) := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k ≤ π.len
  · exact h k hk
  · have hEq : restrictValuesLt π k = restrictValuesLt π π.len := by
      simp only [restrictValuesLt]; refine List.filter_congr fun x hx ↦ ?_
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      rw [Bool.eq_iff_iff, natLtBool_eq_true_iff, natLtBool_eq_true_iff]
      exact ⟨fun _ ↦ (π.perm i).isLt, fun hi ↦ by omega⟩
    rw [hEq]; exact h π.len le_rfl

/-- Fast boolean checker for `IsSimsunPerm`. -/
def isSimsunPermBool (π : FinPerm) : Bool :=
  (List.range (π.len + 1)).all fun k ↦ !hasDoubleDescentBool (restrictValuesLt π k)
/-- Equivalence of `isSimsunPermBool` with `IsSimsunPerm`. -/
theorem isSimsunPermBool_eq_true_iff (π : FinPerm) :
    isSimsunPermBool π = true ↔ IsSimsunPerm π := by
  simp only [isSimsunPermBool, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hasDoubleDescentBool_eq_true_iff,
    isSimsunPerm_iff_le_len]

instance instDecidablePredIsSimsunPerm : DecidablePred IsSimsunPerm := fun π ↦
  decidable_of_iff (isSimsunPermBool π = true) (isSimsunPermBool_eq_true_iff π)

/-- The Brändén–Claesson simsun mesh pattern `(321, {(1, 0), (1, 1), (2, 2)})`. -/
def simsunMesh321 : MeshPattern := mkMesh perm321 [(1, 0), (1, 1), (2, 2)]

private def embTriple {n : ℕ} {i₁ i₂ i₃ : Fin n} (h12 : i₁ < i₂) (h23 : i₂ < i₃) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun | ⟨0, _⟩ => i₁ | ⟨1, _⟩ => i₂ | ⟨2, _⟩ => i₃)
    (by rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r <;> assumption)

private lemma card_fin3_filter (P : Fin 3 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide, Finset.filter_insert,
    Finset.filter_insert, Finset.filter_singleton]; split_ifs <;> simp

private lemma fin_sum3_val_of_lt {n : ℕ} {a b c x : Fin n} (hab : a < b) (hbc : b < c) :
    (if a < x then 1 else 0) + (if b < x then 1 else 0) + (if c < x then 1 else 0) =
      if c < x then 3 else if b < x then 2 else if a < x then 1 else 0 := by
  have : a.val < b.val := hab; have : b.val < c.val := hbc
  simp only [Fin.lt_def]
  by_cases ha : a.val < x.val <;> by_cases hb : b.val < x.val <;> by_cases hc : c.val < x.val <;>
    simp only [ha, hb, hc, ↓reduceIte] <;> omega

private lemma gridBox_simsun_mem_iff {π : FinPerm} (e : Fin 3 ↪o Fin π.len)
    (hv21 : π.perm (e 2) < π.perm (e 1)) (hv10 : π.perm (e 1) < π.perm (e 0))
    {z : Fin π.len} (hz : ∀ r : Fin 3, e r ≠ z) :
    ((gridBox π e z).1.val, (gridBox π e z).2.val) ∈ ([(1, 0), (1, 1), (2, 2)] : List (ℕ × ℕ)) ↔
      (e 0 < z ∧ z < e 1 ∧ π.perm z < π.perm (e 1)) ∨
        (e 1 < z ∧ z < e 2 ∧ π.perm (e 1) < π.perm z ∧ π.perm z < π.perm (e 0)) := by
  have h01 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have h12 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hp0 : e 0 ≠ z := hz 0; have hp1 : e 1 ≠ z := hz 1; have hp2 : e 2 ≠ z := hz 2
  have hv0 : π.perm (e 0) ≠ π.perm z := fun h ↦ hz 0 (π.perm.injective h)
  have hv1 : π.perm (e 1) ≠ π.perm z := fun h ↦ hz 1 (π.perm.injective h)
  have hv2 : π.perm (e 2) ≠ π.perm z := fun h ↦ hz 2 (π.perm.injective h)
  rw [gridBox_fst_val, gridBox_snd_val, card_fin3_filter, card_fin3_filter,
    fin_sum3_val_of_lt h01 h12,
    show (if π.perm (e 0) < π.perm z then 1 else 0) +
        (if π.perm (e 1) < π.perm z then 1 else 0) + (if π.perm (e 2) < π.perm z then 1 else 0) =
      (if π.perm (e 2) < π.perm z then 1 else 0) +
        (if π.perm (e 1) < π.perm z then 1 else 0) + (if π.perm (e 0) < π.perm z then 1 else 0)
      by omega,
    fin_sum3_val_of_lt hv21 hv10]
  split_ifs <;> refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp at h ⊢ <;> omega

private lemma containsMesh_simsunMesh321_iff (π : FinPerm) :
    ContainsMesh π simsunMesh321 ↔
      ∃ i₁ i₂ i₃ : Fin π.len, i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₃ < π.perm i₂ ∧ π.perm i₂ < π.perm i₁ ∧
        (∀ z : Fin π.len, i₁ < z → z < i₂ → π.perm i₂ < π.perm z) ∧
        (∀ z : Fin π.len, i₂ < z → z < i₃ → ¬ (π.perm i₂ < π.perm z ∧ π.perm z < π.perm i₁)) := by
  rw [containsMesh_def]
  change (∃ e : Fin 3 ↪o Fin π.len, IsMeshOccurrence π simsunMesh321 e) ↔ _
  constructor
  · rintro ⟨e, hocc_def⟩
    rcases (isMeshOccurrence_def π simsunMesh321 e).mp hocc_def with ⟨hsub, hocc⟩
    have hiso : ∀ i j : Fin 3, π.perm (e i) < π.perm (e j) ↔ perm321.perm i < perm321.perm j :=
      isOrderIsomorphic_of_subpermAt_eq (p := perm321) e hsub
    have hv21 : π.perm (e 2) < π.perm (e 1) := (hiso 2 1).mpr (by decide)
    have hv10 : π.perm (e 1) < π.perm (e 0) := (hiso 1 0).mpr (by decide)
    refine ⟨e 0, e 1, e 2, e.strictMono (by decide : (0 : Fin 3) < 1),
      e.strictMono (by decide : (1 : Fin 3) < 2), hv21, hv10, fun z hz1 hz2 ↦ ?_,
      fun z hz1 hz2 ⟨hb1, hb2⟩ ↦ ?_⟩
    · have hz : ∀ r : Fin 3, e r ≠ z := fun r ↦ by
        fin_cases r
        · exact hz1.ne
        · exact hz2.ne'
        · exact (hz2.trans (e.strictMono (by decide : (1 : Fin 3) < 2))).ne'
      by_contra hle
      have hvlt := lt_of_le_of_ne (not_lt.mp hle) fun hEq ↦ hz 1 (π.perm.injective hEq.symm)
      exact hocc z hz ((mem_shading_mkMesh (p := perm321)
        (boxes := [(1, 0), (1, 1), (2, 2)])).mpr
        ((gridBox_simsun_mem_iff e hv21 hv10 hz).mpr (Or.inl ⟨hz1, hz2, hvlt⟩)))
    · have hz : ∀ r : Fin 3, e r ≠ z := fun r ↦ by
        fin_cases r
        · exact ((e.strictMono (by decide : (0 : Fin 3) < 1)).trans hz1).ne
        · exact hz1.ne
        · exact hz2.ne'
      exact hocc z hz ((mem_shading_mkMesh (p := perm321)
        (boxes := [(1, 0), (1, 1), (2, 2)])).mpr
        ((gridBox_simsun_mem_iff e hv21 hv10 hz).mpr (Or.inr ⟨hz1, hz2, hb1, hb2⟩)))
  · rintro ⟨i₁, i₂, i₃, h12, h23, hv21, hv10, hleft, hright⟩
    let e : Fin 3 ↪o Fin π.len := embTriple h12 h23
    have hsub : π.subpermAt e = perm321 :=
      (flattenTuple_eq_of_isOrderIsomorphic (π := perm321)
        (π.perm.injective.comp e.injective) rfl fun r s ↦ by
        fin_cases r <;> fin_cases s
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_false (by decide) (not_lt_of_gt hv10)
        · exact iff_of_false (by decide) (not_lt_of_gt (hv21.trans hv10))
        · exact iff_of_true (by decide) hv10
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
        · exact iff_of_false (by decide) (not_lt_of_gt hv21)
        · exact iff_of_true (by decide) (hv21.trans hv10)
        · exact iff_of_true (by decide) hv21
        · exact iff_of_false (lt_irrefl _) (lt_irrefl _)).symm
    refine ⟨e, (isMeshOccurrence_def π simsunMesh321 e).mpr ⟨hsub, fun z hz hmem ↦ ?_⟩⟩
    rcases (gridBox_simsun_mem_iff e hv21 hv10 hz).mp
      ((mem_shading_mkMesh (p := perm321) (boxes := [(1, 0), (1, 1), (2, 2)])).mp hmem) with
      ⟨hz1, hz2, hvlt⟩ | ⟨hz1, hz2, hb1, hb2⟩
    · exact lt_asymm hvlt (hleft z hz1 hz2)
    · exact hright z hz1 hz2 ⟨hb1, hb2⟩

private lemma not_isSimsunPerm_iff_exists_clean_321 (π : FinPerm) :
    ¬ IsSimsunPerm π ↔
      ∃ i₁ i₂ i₃ : Fin π.len, i₁ < i₂ ∧ i₂ < i₃ ∧
        π.perm i₃ < π.perm i₂ ∧ π.perm i₂ < π.perm i₁ ∧
        (∀ z : Fin π.len, i₁ < z → z < i₂ → π.perm i₁ < π.perm z) ∧
        (∀ z : Fin π.len, i₂ < z → z < i₃ → π.perm i₁ < π.perm z) := by
  have hfr_pw : (List.finRange π.len).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h
  rw [isSimsunPerm_def]; push Not; constructor
  · rintro ⟨k, j, hj, hlt1, hlt2⟩
    let S : List (Fin π.len) := (List.finRange π.len).filter fun i ↦ natLtBool (π.perm i).val k
    have hmap : restrictValuesLt π k = S.map (fun i ↦ (π.perm i).val) := by
      simp [restrictValuesLt, S, List.filter_map, Function.comp_def]
    have hjS : j + 2 < S.length := by
      have hlen : (restrictValuesLt π k).length = S.length := by simp [hmap]
      omega
    have hsm : StrictMono (fun idx : Fin S.length ↦ S[idx]) := fun a b hab ↦
      List.pairwise_iff_getElem.mp (hfr_pw.filter _) a.val b.val a.isLt b.isLt hab
    let i₁ := S[j]'(by omega); let i₂ := S[j + 1]'(by omega); let i₃ := S[j + 2]'hjS
    have hi₁k : (π.perm i₁).val < k :=
      natLtBool_eq_true_iff.mp (List.mem_filter.mp (S.getElem_mem (Nat.lt_trans (by omega) hjS))).2
    have hv21 : π.perm i₃ < π.perm i₂ := Fin.lt_def.mpr (by simpa [hmap, i₂, i₃] using hlt1)
    have hv10 : π.perm i₂ < π.perm i₁ := Fin.lt_def.mpr (by simpa [hmap, i₁, i₂] using hlt2)
    have hgap : ∀ m (hm : m + 1 < S.length) (z : Fin π.len),
        S[m]'(by omega) < z → z < S[m + 1]'hm → π.perm i₁ < π.perm z := by
      intro m hm z hz1 hz2; by_contra hle
      have hzk : (π.perm z).val < k := Nat.lt_of_le_of_lt (not_lt.mp hle) hi₁k
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp
        (List.mem_filter.mpr ⟨List.mem_finRange z, natLtBool_eq_true_iff.mpr hzk⟩ : z ∈ S)
      have h1 : m < idx := (hsm.lt_iff_lt (a := ⟨m, by omega⟩) (b := ⟨idx, hidx⟩)).mp hz1
      have h2 : idx < m + 1 := (hsm.lt_iff_lt (a := ⟨idx, hidx⟩) (b := ⟨m + 1, hm⟩)).mp hz2
      omega
    exact ⟨i₁, i₂, i₃,
      hsm (a := ⟨j, by omega⟩) (b := ⟨j + 1, by omega⟩) (Fin.mk_lt_mk.mpr (by omega)),
      hsm (a := ⟨j + 1, by omega⟩) (b := ⟨j + 2, hjS⟩) (Fin.mk_lt_mk.mpr (by omega)),
      hv21, hv10, hgap j (by omega), hgap (j + 1) hjS⟩
  · rintro ⟨i₁, i₂, i₃, h12, h23, hv21, hv10, hleft, hright⟩
    let k := (π.perm i₁).val + 1
    let S : List (Fin π.len) := (List.finRange π.len).filter fun i ↦ natLtBool (π.perm i).val k
    have hmap : restrictValuesLt π k = S.map (fun i ↦ (π.perm i).val) := by
      simp [restrictValuesLt, S, List.filter_map, Function.comp_def]
    have hsm : StrictMono (fun idx : Fin S.length ↦ S[idx]) := fun a b hab ↦
      List.pairwise_iff_getElem.mp (hfr_pw.filter _) a.val b.val a.isLt b.isLt hab
    obtain ⟨j₁, hj₁, hj₁_eq⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mpr ⟨List.mem_finRange i₁, natLtBool_eq_true_iff.mpr (by omega)⟩ : i₁ ∈ S)
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mpr ⟨List.mem_finRange i₂,
        natLtBool_eq_true_iff.mpr (by simp only [Fin.lt_def] at hv10; omega)⟩ : i₂ ∈ S)
    obtain ⟨j₃, hj₃, hj₃_eq⟩ := List.mem_iff_getElem.mp
      (List.mem_filter.mpr ⟨List.mem_finRange i₃,
        natLtBool_eq_true_iff.mpr (by simp only [Fin.lt_def] at hv21 hv10; omega)⟩ : i₃ ∈ S)
    have hj12 : j₁ < j₂ :=
      (hsm.lt_iff_lt (a := ⟨j₁, hj₁⟩) (b := ⟨j₂, hj₂⟩)).mp (hj₁_eq.symm ▸ hj₂_eq.symm ▸ h12)
    have hj23 : j₂ < j₃ :=
      (hsm.lt_iff_lt (a := ⟨j₂, hj₂⟩) (b := ⟨j₃, hj₃⟩)).mp (hj₂_eq.symm ▸ hj₃_eq.symm ▸ h23)
    have hadj : ∀ a b (ha : a < b) (hb : b < S.length),
        (∀ z : Fin π.len, S[a]'(ha.trans hb) < z → z < S[b]'hb → π.perm i₁ < π.perm z) →
        b = a + 1 := by
      intro a b ha hb hnone; by_contra hne; have hm : a + 1 < b := by omega
      have hzk : (π.perm (S[a + 1]'(hm.trans hb))).val < k :=
        natLtBool_eq_true_iff.mp (List.mem_filter.mp (S.getElem_mem (hm.trans hb))).2
      have hgt := hnone (S[a + 1]'(hm.trans hb))
        (hsm (a := ⟨a, ha.trans hb⟩) (b := ⟨a + 1, hm.trans hb⟩) (Fin.mk_lt_mk.mpr (by omega)))
        (hsm (a := ⟨a + 1, hm.trans hb⟩) (b := ⟨b, hb⟩) (Fin.mk_lt_mk.mpr hm))
      simp only [Fin.lt_def] at hgt; omega
    have hj12_adj : j₂ = j₁ + 1 :=
      hadj j₁ j₂ hj12 hj₂ fun z hz1 hz2 ↦ hleft z (hj₁_eq ▸ hz1) (hj₂_eq ▸ hz2)
    have hj23_adj : j₃ = j₂ + 1 :=
      hadj j₂ j₃ hj23 hj₃ fun z hz1 hz2 ↦ hright z (hj₂_eq ▸ hz1) (hj₃_eq ▸ hz2)
    subst hj12_adj hj23_adj; rw [← hj₃_eq, ← hj₂_eq] at hv21; rw [← hj₂_eq, ← hj₁_eq] at hv10
    exact ⟨k, (hasDoubleDescent_def _).mpr ⟨j₁, by simpa [hmap] using hj₃,
      by simpa [hmap] using Fin.lt_def.mp hv21, by simpa [hmap] using Fin.lt_def.mp hv10⟩⟩

/-- All-`n` Brändén–Claesson characterization of simsun permutations as avoiders of
`(321, {(1, 0), (1, 1), (2, 2)})`. -/
theorem isSimsunPerm_iff_avoidsMesh (π : FinPerm) :
    IsSimsunPerm π ↔ AvoidsMesh π simsunMesh321 := by
  rw [← not_iff_not, avoidsMesh_iff, not_not, not_isSimsunPerm_iff_exists_clean_321,
    containsMesh_simsunMesh321_iff]
  constructor
  · rintro ⟨i₁, i₂, i₃, h12, h23, hv21, hv10, hleft, hright⟩
    refine ⟨i₁, i₂, i₃, h12, h23, hv21, hv10, fun z hz1 hz2 ↦ hv10.trans (hleft z hz1 hz2),
      fun z hz1 hz2 ⟨_, hb2⟩ ↦ lt_asymm hb2 (hright z hz1 hz2)⟩
  · rintro ⟨i₁₀, i₂₀, i₃₀, h0⟩
    suffices ∀ d : ℕ, ∀ i₁ i₂ i₃ : Fin π.len, i₃.val - i₁.val ≤ d →
        (i₁ < i₂ ∧ i₂ < i₃ ∧ π.perm i₃ < π.perm i₂ ∧ π.perm i₂ < π.perm i₁ ∧
          (∀ z : Fin π.len, i₁ < z → z < i₂ → π.perm i₂ < π.perm z) ∧
          (∀ z : Fin π.len, i₂ < z → z < i₃ → ¬ (π.perm i₂ < π.perm z ∧ π.perm z < π.perm i₁))) →
        ∃ j₁ j₂ j₃ : Fin π.len, j₁ < j₂ ∧ j₂ < j₃ ∧
          π.perm j₃ < π.perm j₂ ∧ π.perm j₂ < π.perm j₁ ∧
          (∀ z : Fin π.len, j₁ < z → z < j₂ → π.perm j₁ < π.perm z) ∧
          (∀ z : Fin π.len, j₂ < z → z < j₃ → π.perm j₁ < π.perm z) from
      this (i₃₀.val - i₁₀.val) i₁₀ i₂₀ i₃₀ le_rfl h0
    intro d; induction d with
    | zero => rintro i₁ i₂ i₃ hd ⟨h12, h23, _⟩; simp only [Fin.lt_def] at h12 h23; omega
    | succ d ih =>
      rintro i₁ i₂ i₃ hd ⟨h12, h23, hv21, hv10, hleft, hright⟩
      by_cases hbadL : ∃ z : Fin π.len, i₁ < z ∧ z < i₂ ∧ π.perm z < π.perm i₁
      · rcases hbadL with ⟨z, hz1, hz2, hvz⟩
        have hvz2 : π.perm i₂ < π.perm z := hleft z hz1 hz2
        have hspan : i₃.val - z.val ≤ d := by simp only [Fin.lt_def] at hz1 hz2 h23; omega
        exact ih z i₂ i₃ hspan ⟨hz2, h23, hv21, hvz2, fun w hw1 hw2 ↦ hleft w (hz1.trans hw1) hw2,
          fun w hw1 hw2 ⟨hb1, hb2⟩ ↦ hright w hw1 hw2 ⟨hb1, hb2.trans hvz⟩⟩
      · by_cases hbadR : ∃ z : Fin π.len, i₂ < z ∧ z < i₃ ∧ π.perm z < π.perm i₁
        · rcases hbadR with ⟨z, hz1, hz2, hvz⟩
          have hvz2 : π.perm z < π.perm i₂ := by
            rcases lt_trichotomy (π.perm z) (π.perm i₂) with hlt | hEq | hgt
            · exact hlt
            · exact absurd (π.perm.injective hEq) hz1.ne'
            · exact absurd ⟨hgt, hvz⟩ (hright z hz1 hz2)
          have hspan : z.val - i₁.val ≤ d := by simp only [Fin.lt_def] at h12 hz1 hz2; omega
          exact ih i₁ i₂ z hspan ⟨h12, hz1, hvz2, hv10, hleft,
            fun w hw1 hw2 ↦ hright w hw1 (hw2.trans hz2)⟩
        · push Not at hbadL hbadR
          refine ⟨i₁, i₂, i₃, h12, h23, hv21, hv10, fun z hz1 hz2 ↦ ?_, fun z hz1 hz2 ↦ ?_⟩
          · exact lt_of_le_of_ne (hbadL z hz1 hz2) fun hEq ↦ hz1.ne (π.perm.injective hEq)
          · exact lt_of_le_of_ne (hbadR z hz1 hz2)
              fun hEq ↦ (h12.trans hz1).ne (π.perm.injective hEq)

/-- Set-level equality of simsun permutations with `avoidsSet {simsunMesh321}`. -/
theorem simsunSet_eq_avoidsSet :
    {π : FinPerm | IsSimsunPerm π} = avoidsSet {simsunMesh321} := by
  ext π; simpa [mem_avoidsSet] using isSimsunPerm_iff_avoidsMesh π

/-- `{simsunMesh321}` is a minimal mesh-pattern basis for simsun permutations. -/
theorem isMeshBasis_simsun :
    IsMeshBasis ({simsunMesh321} : Set MeshPattern) {π : FinPerm | IsSimsunPerm π} := by
  rw [simsunSet_eq_avoidsSet]; exact isMeshBasis_singleton

/-- `BiSC` run on simsun permutations of length at most `5` with `m = 3` rediscovers the exact
singleton mesh basis `{(321, {(1, 0), (1, 1), (2, 2)})}`. -/
theorem biscOnSet_simsun_five_three :
    biscOnSet {π : FinPerm | IsSimsunPerm π} 5 3 = {simsunMesh321} := by
  rw [biscOnSet_eq_biscPredList_toFinset isSimsunPermBool_eq_true_iff]
  exact toFinset_eq_singleton_of_eq (by decide)

/-- Global recovery of simsun permutations by `biscOnSet` at `(n, m) = (5, 3)`. -/
theorem simsunSet_eq_avoidsSet_biscOnSet :
    {π : FinPerm | IsSimsunPerm π} =
      avoidsSet (biscOnSet {π : FinPerm | IsSimsunPerm π} 5 3 : Set MeshPattern) := by
  rw [biscOnSet_simsun_five_three, Finset.coe_singleton, simsunSet_eq_avoidsSet]

end Papers.arxiv_2411_17778
