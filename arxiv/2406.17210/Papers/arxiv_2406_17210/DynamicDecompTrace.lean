module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
public import Papers.arxiv_2406_17210.StaticCuts
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decremental Ball-Carving Trace Machinery

Internal state-machine and prefix-conditioning lemmas backing Lemma 5.2
(`Papers.arxiv_2406_17210.DynamicDecomp`).

## Main definitions

* `CarveState`: state of the decremental ball-carving partition (`part`, `nextId`, `splitsUsed`).
* `decTrace`: deterministic-on-tape trace running up to `n` ball-carving steps per update.

## Main results

* `decTrace_inv`, `decTrace_refines`, `decTrace_zero_eq`, `decTrace_halves_on_change`,
  `decTrace_diam_le`: deterministic structural, halving, and diameter invariants.
* `edgeCutAt_prob_le` and `card_edgeCutAt_or_halved_le`: prefix-conditioned supermartingale
  edge-cut probability bound on the truncated-geometric tape.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Deterministic-on-Tape Ball-Carving State Machine -/

/-- State of the decremental ball-carving algorithm on `n` vertices. -/
structure CarveState (V : Type*) (n : ℕ) where
  /-- Current cluster identifier of each vertex. -/
  part : V → Fin n
  /-- Next fresh cluster identifier (`1 ≤ nextId ≤ n`). -/
  nextId : ℕ
  /-- Number of random-tape entries consumed so far. -/
  splitsUsed : ℕ

/-- A vertex `z` is a light center for `part` at radius `rMax` if its cluster has `d`-diameter
exceeding `2 * rMax` while the `rMax`-ball around `z` inside its cluster has at most half the
cluster's vertices. -/
def isLightCenter {V : Type*} [Fintype V] {n : ℕ}
    (d : V → V → ℝ) (part : V → Fin n) (rMax : ℝ) (z : V) : Prop :=
  (∃ v : V, part v = part z ∧ 2 * rMax < d z v) ∧
  2 * (@Finset.filter V (fun x : V ↦ part x = part z ∧ d z x ≤ rMax)
        (Classical.decPred _) Finset.univ).card ≤
    (Finset.univ.filter fun x : V ↦ part x = part z).card

theorem exists_lightCenter_of_diam_gt {V : Type*} [Fintype V] {n : ℕ}
    {d : V → V → ℝ}
    (hd_comm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {part : V → Fin n} {rMax : ℝ} {u v : V}
    (hpart : part u = part v) (hgt : 2 * rMax < d u v) :
    ∃ z : V, isLightCenter d part rMax z := by
  classical
  let C := Finset.univ.filter fun x : V ↦ part x = part u
  let Bu := Finset.univ.filter fun x : V ↦ part x = part u ∧ d u x ≤ rMax
  let Bv := Finset.univ.filter fun x : V ↦ part x = part v ∧ d v x ≤ rMax
  have hdisj : Disjoint Bu Bv := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    have h1 := (Finset.mem_filter.mp hxu).2.2
    have h2 := (Finset.mem_filter.mp hxv).2.2
    have htri := hd_tri u x v
    rw [hd_comm x v] at htri
    linarith
  have hsub : Bu ∪ Bv ⊆ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxu | hxv
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxu).2.1⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxv).2.1.trans hpart.symm⟩
  have hsum : Bu.card + Bv.card ≤ C.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hCv : (Finset.univ.filter fun x : V ↦ part x = part v) = C := by
    ext x; simp [C, hpart]
  by_cases hu : 2 * Bu.card ≤ C.card
  · refine ⟨u, ⟨v, hpart.symm, hgt⟩, ?_⟩
    convert hu using 2
    congr 1; ext x; simp [Bu]
  · refine ⟨v, ⟨u, hpart, by rwa [hd_comm]⟩, ?_⟩
    have hv_le : 2 * Bv.card ≤ C.card := by omega
    rw [← hCv] at hv_le
    convert hv_le using 2
    congr 1; ext x; simp [Bv]

/-- Deterministic choice of light center minimizing `enum z`. -/
noncomputable def chooseLightCenter {V : Type*} [Fintype V] {n : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (part : V → Fin n) (rMax : ℝ)
    (hex : ∃ z : V, isLightCenter d part rMax z) : V := by
  classical
  let S := Finset.univ.filter fun z : V ↦ isLightCenter d part rMax z
  have hne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  exact enum.symm ((S.image enum).min' (hne.image enum))

theorem chooseLightCenter_spec {V : Type*} [Fintype V] {n : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (part : V → Fin n) (rMax : ℝ)
    (hex : ∃ z : V, isLightCenter d part rMax z) :
    isLightCenter d part rMax (chooseLightCenter enum d part rMax hex) := by
  classical
  unfold chooseLightCenter
  dsimp only
  set S := Finset.univ.filter fun z : V ↦ isLightCenter d part rMax z
  have hne : S.Nonempty := by
    obtain ⟨z, hz⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  have hmem := Finset.min'_mem (S.image enum) (hne.image enum)
  rcases Finset.mem_image.mp hmem with ⟨z, hzS, hzEq⟩
  rw [← hzEq, Equiv.symm_apply_apply]
  exact (Finset.mem_filter.mp hzS).2

/-- Condition enabling a single ball-carving step (independent of the random tape `ω`). -/
@[expose] def isActiveStep {V : Type*} [Fintype V] {n : ℕ}
    (d : V → V → ℝ) (rMax : ℝ) (st : CarveState V n) : Prop :=
  (∃ z : V, isLightCenter d st.part rMax z) ∧ st.nextId < n ∧ st.splitsUsed < n

/-- Ball-carving radius associated to tape entry `k : Fin (K + 1)`: `k * s` when `k < K`,
and `0` on the cap outcome `k = K`. -/
def carveRad (K : ℕ) (s : ℝ) (k : Fin (K + 1)) : ℝ :=
  if k.val < K then (k.val : ℝ) * s else 0

theorem carveRad_of_lt {K : ℕ} {s : ℝ} {k : Fin (K + 1)} (hk : k.val < K) :
    carveRad K s k = (k.val : ℝ) * s := by
  unfold carveRad; simp only [hk, ↓reduceIte]

theorem carveRad_nonneg {K : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin (K + 1)) :
    0 ≤ carveRad K s k := by
  unfold carveRad
  split_ifs
  · positivity
  · exact le_rfl

theorem carveRad_le {K : ℕ} {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s)
    (hKs : (K : ℝ) * s = rMax) (k : Fin (K + 1)) :
    carveRad K s k ≤ rMax := by
  unfold carveRad
  split_ifs with hk
  · have hle : (k.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.le
    nlinarith
  · exact hrMax

/-- Single deterministic-on-tape ball-carving transition. -/
noncomputable def carveOneStep {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ)
    (ω : Fin n → Fin (K + 1)) (st : CarveState V n) : CarveState V n :=
  @dite _ (isActiveStep d rMax st) (Classical.propDecidable _)
    (fun h ↦
      let z := chooseLightCenter enum d st.part rMax h.1
      let rad := carveRad K s (ω ⟨st.splitsUsed, h.2.2⟩)
      let newPart : V → Fin n := fun x ↦
        @ite _ (st.part x = st.part z ∧ d z x ≤ rad) (Classical.propDecidable _)
          ⟨st.nextId, h.2.1⟩ (st.part x)
      ⟨newPart, st.nextId + 1, st.splitsUsed + 1⟩)
    (fun _ ↦ st)

theorem carveOneStep_of_not_active {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ)
    (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (h : ¬ isActiveStep d rMax st) :
    carveOneStep enum d rMax s ω st = st := by
  unfold carveOneStep
  simp only [h, ↓reduceDIte]

theorem carveOneStep_part_of_active {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ)
    (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (h : isActiveStep d rMax st) (x : V) :
    (carveOneStep enum d rMax s ω st).part x =
      let z := chooseLightCenter enum d st.part rMax h.1
      let rad := carveRad K s (ω ⟨st.splitsUsed, h.2.2⟩)
      @ite _ (st.part x = st.part z ∧ d z x ≤ rad) (Classical.propDecidable _)
        ⟨st.nextId, h.2.1⟩ (st.part x) := by
  unfold carveOneStep
  simp only [h, ↓reduceDIte]

theorem carveOneStep_nextId_of_active {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ)
    (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (h : isActiveStep d rMax st) :
    (carveOneStep enum d rMax s ω st).nextId = st.nextId + 1 := by
  unfold carveOneStep
  simp only [h, ↓reduceDIte]

theorem carveOneStep_splitsUsed_of_active {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ)
    (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (h : isActiveStep d rMax st) :
    (carveOneStep enum d rMax s ω st).splitsUsed = st.splitsUsed + 1 := by
  unfold carveOneStep
  simp only [h, ↓reduceDIte]

/-- Core structural invariant maintained by `carveOneStep` and `decTrace`. -/
def CarveInv {V : Type*} {n : ℕ} (st : CarveState V n) : Prop :=
  (∀ k : Fin n, k.val < st.nextId → ∃ v : V, st.part v = k) ∧
  (∀ v : V, (st.part v).val < st.nextId) ∧
  st.splitsUsed + 1 ≤ st.nextId ∧
  st.nextId ≤ n

theorem CarveInv.part_lt {V : Type*} {n : ℕ} {st : CarveState V n}
    (h : CarveInv st) (v : V) : (st.part v).val < st.nextId :=
  h.2.1 v

theorem CarveInv.nextId_lt_of_two_in_cluster {V : Type*} [Fintype V] {n : ℕ}
    (hn : Fintype.card V = n) {st : CarveState V n} (hinv : CarveInv st)
    {u v : V} (huv : u ≠ v) (hpart : st.part u = st.part v) :
    st.nextId < n := by
  by_contra hge
  have hle : st.nextId ≤ n := hinv.2.2.2
  have heq : st.nextId = n := by omega
  have hsurj : Function.Surjective st.part := fun k ↦ hinv.1 k (by rw [heq]; exact k.isLt)
  have hcard : Fintype.card V = Fintype.card (Fin n) := by rw [hn, Fintype.card_fin]
  have hinj : Function.Injective st.part :=
    ((Fintype.bijective_iff_surjective_and_card st.part).mpr ⟨hsurj, hcard⟩).1
  exact huv (hinj hpart)

theorem carveOneStep_preserves_inv {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) {d : V → V → ℝ} (hd_self : ∀ x, d x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s)
    (hKs : (K : ℝ) * s = rMax) (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (hinv : CarveInv st) :
    CarveInv (carveOneStep enum d rMax s ω st) := by
  classical
  by_cases h : isActiveStep d rMax st
  · set z := chooseLightCenter enum d st.part rMax h.1
    have hz : isLightCenter d st.part rMax z := chooseLightCenter_spec enum d st.part rMax h.1
    set rad : ℝ := carveRad K s (ω ⟨st.splitsUsed, h.2.2⟩)
    have hrad0 : 0 ≤ rad := carveRad_nonneg hs.le _
    have hrad_le : rad ≤ rMax := carveRad_le hrMax hs hKs _
    let B := Finset.univ.filter fun x : V ↦ st.part x = st.part z ∧ d z x ≤ rad
    let Br := Finset.univ.filter fun x : V ↦ st.part x = st.part z ∧ d z x ≤ rMax
    let C := Finset.univ.filter fun x : V ↦ st.part x = st.part z
    have hB_sub_Br : B ⊆ Br := fun x hx ↦ by
      have hmx := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmx.1, hmx.2.trans hrad_le⟩
    have hBr_le : 2 * Br.card ≤ C.card := by
      have h2 := hz.2
      convert h2 using 2
      congr 1; ext x; simp [Br]
    have hB_le : 2 * B.card ≤ C.card := by
      have hcard := Finset.card_le_card hB_sub_Br
      omega
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl, by rw [hd_self]; exact hrad0⟩
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨z, hzB⟩
    have hB_lt_C : B.card < C.card := by omega
    have hB_sub_C : B ⊆ C := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩
    have hrem : (C \ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hcard : (C \ B).card = 0 := by rw [hempty, Finset.card_empty]
      rw [Finset.card_sdiff_of_subset hB_sub_C] at hcard
      omega
    obtain ⟨w₀, hw₀⟩ := hrem
    have hw₀C : st.part w₀ = st.part z := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₀).1).2
    have hw₀nB : ¬ (st.part w₀ = st.part z ∧ d z w₀ ≤ rad) := fun hc ↦
      (Finset.mem_sdiff.mp hw₀).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hc⟩)
    have hnext := carveOneStep_nextId_of_active enum d rMax s ω h
    have hspl := carveOneStep_splitsUsed_of_active enum d rMax s ω h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cid hcid
      rw [hnext] at hcid
      by_cases hlast : cid.val = st.nextId
      · refine ⟨z, ?_⟩
        rw [carveOneStep_part_of_active enum d rMax s ω h z]
        dsimp only
        have hzcond : st.part z = st.part z ∧ d z z ≤ rad := ⟨rfl, by rw [hd_self]; exact hrad0⟩
        split_ifs with hc
        · exact Fin.ext hlast.symm
        · exact absurd hzcond hc
      · have hlt : cid.val < st.nextId := by omega
        by_cases hcz : cid = st.part z
        · refine ⟨w₀, ?_⟩
          rw [carveOneStep_part_of_active enum d rMax s ω h w₀]
          dsimp only
          split_ifs with hc
          · exact absurd hc hw₀nB
          · exact hw₀C.trans hcz.symm
        · obtain ⟨v, hv⟩ := hinv.1 cid hlt
          refine ⟨v, ?_⟩
          rw [carveOneStep_part_of_active enum d rMax s ω h v]
          dsimp only
          split_ifs with hc
          · exact absurd (hv.symm.trans hc.1) hcz
          · exact hv
    · intro v
      rw [hnext, carveOneStep_part_of_active enum d rMax s ω h v]
      dsimp only
      split_ifs
      · simp
      · have := hinv.2.1 v; omega
    · rw [hnext, hspl]
      have := hinv.2.2.1; omega
    · rw [hnext]
      have := h.2.1; omega
  · rw [carveOneStep_of_not_active enum d rMax s ω h]
    exact hinv

theorem carveOneStep_refines {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ) (ω : Fin n → Fin (K + 1))
    {st : CarveState V n} (hinv : CarveInv st) (u v : V)
    (heq : (carveOneStep enum d rMax s ω st).part u =
      (carveOneStep enum d rMax s ω st).part v) :
    st.part u = st.part v := by
  classical
  by_cases h : isActiveStep d rMax st
  · rw [carveOneStep_part_of_active enum d rMax s ω h u,
      carveOneStep_part_of_active enum d rMax s ω h v] at heq
    dsimp only at heq
    split_ifs at heq with hu hv hv
    · exact hu.1.trans hv.1.symm
    · exfalso
      have hval := congrArg Fin.val heq
      have hlt := hinv.2.1 v
      simp at hval; omega
    · exfalso
      have hval := congrArg Fin.val heq
      have hlt := hinv.2.1 u
      simp at hval; omega
    · exact heq
  · rwa [carveOneStep_of_not_active enum d rMax s ω h] at heq

theorem carveOneStep_zero_eq {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) {d : V → V → ℝ}
    (hd_comm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) {st : CarveState V n} {u v : V}
    (hpart : st.part u = st.part v) (hd0 : d u v = 0) :
    (carveOneStep enum d rMax s ω st).part u = (carveOneStep enum d rMax s ω st).part v := by
  classical
  by_cases h : isActiveStep d rMax st
  · rw [carveOneStep_part_of_active enum d rMax s ω h u,
      carveOneStep_part_of_active enum d rMax s ω h v]
    dsimp only
    set z := chooseLightCenter enum d st.part rMax h.1
    have hdz : d z u = d z v := le_antisymm
      ((hd_tri z v u).trans (by rw [hd_comm v u]; linarith))
      ((hd_tri z u v).trans (by linarith))
    simp only [hpart, hdz]
    split_ifs <;> rfl
  · rw [carveOneStep_of_not_active enum d rMax s ω h]
    exact hpart

theorem carveOneStep_halves_on_change {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) {d : V → V → ℝ} {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s)
    (hKs : (K : ℝ) * s = rMax) (ω : Fin n → Fin (K + 1)) {st : CarveState V n}
    (hinv : CarveInv st) {v : V}
    (hchg : (carveOneStep enum d rMax s ω st).part v ≠ st.part v) :
    2 * (Finset.univ.filter fun x : V ↦
        (carveOneStep enum d rMax s ω st).part x =
          (carveOneStep enum d rMax s ω st).part v).card ≤
      (Finset.univ.filter fun x : V ↦ st.part x = st.part v).card := by
  classical
  by_cases h : isActiveStep d rMax st
  · set z := chooseLightCenter enum d st.part rMax h.1
    have hz : isLightCenter d st.part rMax z := chooseLightCenter_spec enum d st.part rMax h.1
    set rad : ℝ := carveRad K s (ω ⟨st.splitsUsed, h.2.2⟩)
    have hrad_le : rad ≤ rMax := carveRad_le hrMax hs hKs _
    have hv_part := carveOneStep_part_of_active enum d rMax s ω h v
    dsimp only at hv_part
    have hv_cond : st.part v = st.part z ∧ d z v ≤ rad := by
      by_contra hnc
      rw [hv_part] at hchg
      split_ifs at hchg with hc
      · exact hnc hc
      · exact hchg rfl
    have hnewv : (carveOneStep enum d rMax s ω st).part v = ⟨st.nextId, h.2.1⟩ := by
      rw [hv_part]
      split_ifs with hc
      · rfl
      · exact absurd hv_cond hc
    let Br := Finset.univ.filter fun x : V ↦ st.part x = st.part z ∧ d z x ≤ rMax
    let C := Finset.univ.filter fun x : V ↦ st.part x = st.part z
    have hsub : (Finset.univ.filter fun x : V ↦
          (carveOneStep enum d rMax s ω st).part x =
            (carveOneStep enum d rMax s ω st).part v) ⊆ Br := by
      intro x hx
      have hmx := (Finset.mem_filter.mp hx).2
      rw [hnewv, carveOneStep_part_of_active enum d rMax s ω h x] at hmx
      dsimp only at hmx
      split_ifs at hmx with hxc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxc.1, hxc.2.trans hrad_le⟩
      · have hval := congrArg Fin.val hmx
        have hlt := hinv.2.1 x
        simp at hval; omega
    have hcard_le := Finset.card_le_card hsub
    have hBr_le : 2 * Br.card ≤ C.card := by
      have h2 := hz.2
      convert h2 using 2
      congr 1; ext x; simp [Br]
    have hCv : (Finset.univ.filter fun x : V ↦ st.part x = st.part v) = C := by
      ext x; simp [C, hv_cond.1]
    have hfinal : 2 * (Finset.univ.filter fun x : V ↦
        (carveOneStep enum d rMax s ω st).part x =
          (carveOneStep enum d rMax s ω st).part v).card ≤ C.card := by omega
    rw [← hCv] at hfinal
    convert hfinal using 2
  · rw [carveOneStep_of_not_active enum d rMax s ω h] at hchg
    exact absurd rfl hchg

theorem carveOneStep_id_unchanged_or_ge {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ) (ω : Fin n → Fin (K + 1))
    (st : CarveState V n) (v : V) :
    (carveOneStep enum d rMax s ω st).part v = st.part v ∨
      st.nextId ≤ ((carveOneStep enum d rMax s ω st).part v).val := by
  classical
  by_cases h : isActiveStep d rMax st
  · rw [carveOneStep_part_of_active enum d rMax s ω h v]
    dsimp only
    split_ifs
    · right; simp
    · left; rfl
  · rw [carveOneStep_of_not_active enum d rMax s ω h]
    left; rfl

theorem carveOneStep_nextId_mono {V : Type*} [Fintype V] {n K : ℕ}
    (enum : V ≃ Fin n) (d : V → V → ℝ) (rMax s : ℝ) (ω : Fin n → Fin (K + 1))
    (st : CarveState V n) :
    st.nextId ≤ (carveOneStep enum d rMax s ω st).nextId ∧
    st.splitsUsed ≤ (carveOneStep enum d rMax s ω st).splitsUsed ∧
    (carveOneStep enum d rMax s ω st).splitsUsed ≤ st.splitsUsed + 1 := by
  by_cases h : isActiveStep d rMax st
  · rw [carveOneStep_nextId_of_active enum d rMax s ω h,
      carveOneStep_splitsUsed_of_active enum d rMax s ω h]
    omega
  · rw [carveOneStep_of_not_active enum d rMax s ω h]
    omega

/-! ### Full Dynamic Trace Over `Q + 1` Steps -/

/-- Full 1-dimensional trace executing up to `n` ball-carving steps per time step
`t ∈ Fin (Q + 1)`. -/
noncomputable def decTrace {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) : ℕ → CarveState V n
  | 0 => ⟨fun _ ↦ ⟨0, hn⟩, 1, 0⟩
  | m + 1 =>
    if h : m / n < Q + 1 then
      carveOneStep enum (d ⟨m / n, h⟩) rMax s ω (decTrace hn enum d rMax s ω m)
    else
      decTrace hn enum d rMax s ω m

theorem decTrace_zero {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) :
    decTrace hn enum d rMax s ω 0 = ⟨fun _ ↦ ⟨0, hn⟩, 1, 0⟩ := by
  rfl

theorem decTrace_succ {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) (m : ℕ) :
    decTrace hn enum d rMax s ω (m + 1) =
      if h : m / n < Q + 1 then
        carveOneStep enum (d ⟨m / n, h⟩) rMax s ω (decTrace hn enum d rMax s ω m)
      else
        decTrace hn enum d rMax s ω m := by
  rfl

theorem decTrace_inv {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (ω : Fin n → Fin (K + 1)) (m : ℕ) :
    CarveInv (decTrace hn enum d rMax s ω m) := by
  induction m with
  | zero =>
    rw [decTrace_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hk0 : k.val = 0 := by dsimp at hk; omega
      exact ⟨v₀, Fin.ext hk0.symm⟩
    · intro v; simp
    · simp
    · simp; omega
  | succ m ih =>
    rw [decTrace_succ]
    split_ifs with h
    · exact carveOneStep_preserves_inv enum (hd_self _) hrMax hs hKs ω ih
    · exact ih

theorem decTrace_mono {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    (decTrace hn enum d rMax s ω m₁).nextId ≤ (decTrace hn enum d rMax s ω m₂).nextId ∧
    (decTrace hn enum d rMax s ω m₁).splitsUsed ≤ (decTrace hn enum d rMax s ω m₂).splitsUsed := by
  induction hle with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    change _ ≤ (decTrace hn enum d rMax s ω (m + 1)).nextId ∧
      _ ≤ (decTrace hn enum d rMax s ω (m + 1)).splitsUsed
    rw [decTrace_succ]
    split_ifs with h
    · have hm := carveOneStep_nextId_mono enum (d ⟨m / n, h⟩) rMax s ω
        (decTrace hn enum d rMax s ω m)
      exact ⟨ih.1.trans hm.1, ih.2.trans hm.2.1⟩
    · exact ih

theorem decTrace_refines {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (ω : Fin n → Fin (K + 1)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (u v : V)
    (heq : (decTrace hn enum d rMax s ω m₂).part u = (decTrace hn enum d rMax s ω m₂).part v) :
    (decTrace hn enum d rMax s ω m₁).part u = (decTrace hn enum d rMax s ω m₁).part v := by
  induction hle with
  | refl => exact heq
  | @step m _ ih =>
    apply ih
    change (decTrace hn enum d rMax s ω (m + 1)).part u =
      (decTrace hn enum d rMax s ω (m + 1)).part v at heq
    rw [decTrace_succ] at heq
    split_ifs at heq with h
    · exact carveOneStep_refines enum (d ⟨m / n, h⟩) rMax s ω
        (decTrace_inv hn enum hd_self hrMax hs hKs ω m) u v heq
    · exact heq

theorem decTrace_zero_eq {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_comm : ∀ t x y, d t x y = d t y x)
    (hd_tri : ∀ t x y z, d t x z ≤ d t x y + d t y z)
    (hd_nonneg : ∀ t x y, 0 ≤ d t x y)
    (hd_mono : ∀ {t₁ t₂ : Fin (Q + 1)}, t₁ ≤ t₂ → ∀ x y, d t₁ x y ≤ d t₂ x y)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) (t : Fin (Q + 1)) {u v : V}
    (hd0 : d t u v = 0) {m : ℕ} (hm : m ≤ n * (t.val + 1)) :
    (decTrace hn enum d rMax s ω m).part u = (decTrace hn enum d rMax s ω m).part v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev := ih (by omega)
    rw [decTrace_succ]
    split_ifs with h
    · have hdiv_le : m / n ≤ t.val := by
        have hlt : m < (t.val + 1) * n := by rw [mul_comm]; omega
        have h1 : m / n < t.val + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
        omega
      have hd0' : d ⟨m / n, h⟩ u v = 0 := le_antisymm
        ((hd_mono (show (⟨m / n, h⟩ : Fin (Q + 1)) ≤ t from hdiv_le) u v).trans hd0.le)
        (hd_nonneg _ u v)
      exact carveOneStep_zero_eq enum (hd_comm _) (hd_tri _) rMax s ω hprev hd0'
    · exact hprev

theorem decTrace_id_ge_of_change {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (v : V)
    (hne : (decTrace hn enum d rMax s ω m₂).part v ≠ (decTrace hn enum d rMax s ω m₁).part v) :
    (decTrace hn enum d rMax s ω m₁).nextId ≤ ((decTrace hn enum d rMax s ω m₂).part v).val := by
  induction hle with
  | refl => exact absurd rfl hne
  | @step m hle' ih =>
    change (decTrace hn enum d rMax s ω (m + 1)).part v ≠ _ at hne
    change _ ≤ ((decTrace hn enum d rMax s ω (m + 1)).part v).val
    by_cases hsame : (decTrace hn enum d rMax s ω (m + 1)).part v =
        (decTrace hn enum d rMax s ω m).part v
    · rw [hsame]
      exact ih (by rwa [hsame] at hne)
    · rw [decTrace_succ] at hsame ⊢
      split_ifs at hsame ⊢ with h
      · rcases carveOneStep_id_unchanged_or_ge enum (d ⟨m / n, h⟩) rMax s ω
            (decTrace hn enum d rMax s ω m) v with h1 | h2
        · exact absurd h1 hsame
        · exact (decTrace_mono hn enum d rMax s ω hle').1.trans h2
      · exact absurd rfl hsame

theorem decTrace_halves_on_change {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (ω : Fin n → Fin (K + 1)) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (v : V)
    (hne : (decTrace hn enum d rMax s ω m₂).part v ≠ (decTrace hn enum d rMax s ω m₁).part v) :
    2 * (Finset.univ.filter fun x : V ↦
        (decTrace hn enum d rMax s ω m₂).part x = (decTrace hn enum d rMax s ω m₂).part v).card ≤
      (Finset.univ.filter fun x : V ↦
        (decTrace hn enum d rMax s ω m₁).part x =
          (decTrace hn enum d rMax s ω m₁).part v).card := by
  classical
  induction hle with
  | refl => exact absurd rfl hne
  | @step m hle' ih =>
    change (decTrace hn enum d rMax s ω (m + 1)).part v ≠ _ at hne
    have hsub : (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω (m + 1)).part x =
            (decTrace hn enum d rMax s ω (m + 1)).part v) ⊆
        Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω m).part x = (decTrace hn enum d rMax s ω m).part v := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        decTrace_refines hn enum hd_self hrMax hs hKs ω (Nat.le_succ m) x v
          (Finset.mem_filter.mp hx).2⟩
    have hsub_le := Finset.card_le_card hsub
    by_cases hsame : (decTrace hn enum d rMax s ω (m + 1)).part v =
        (decTrace hn enum d rMax s ω m).part v
    · have hih := ih (by rwa [hsame] at hne)
      have hres : 2 * (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω (m + 1)).part x =
            (decTrace hn enum d rMax s ω (m + 1)).part v).card ≤
        (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω m₁).part x =
            (decTrace hn enum d rMax s ω m₁).part v).card := by
        have hih' : 2 * (Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω m).part x = (decTrace hn enum d rMax s ω m).part v).card ≤
          (Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω m₁).part x =
              (decTrace hn enum d rMax s ω m₁).part v).card := by
          convert hih using 2
        omega
      convert hres using 2
    · have hstep_half : 2 * (Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω (m + 1)).part x =
              (decTrace hn enum d rMax s ω (m + 1)).part v).card ≤
          (Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω m).part x =
              (decTrace hn enum d rMax s ω m).part v).card := by
        rw [decTrace_succ] at hsame ⊢
        split_ifs at hsame ⊢ with h
        · have h1 := carveOneStep_halves_on_change enum hrMax hs hKs ω
            (decTrace_inv hn enum hd_self hrMax hs hKs ω m) hsame
          convert h1 using 2
        · exact absurd rfl hsame
      have hsub1 : (Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω m).part x = (decTrace hn enum d rMax s ω m).part v) ⊆
          Finset.univ.filter fun x : V ↦
            (decTrace hn enum d rMax s ω m₁).part x = (decTrace hn enum d rMax s ω m₁).part v := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          decTrace_refines hn enum hd_self hrMax hs hKs ω hle' x v
            (Finset.mem_filter.mp hx).2⟩
      have hcard1 := Finset.card_le_card hsub1
      have hres : 2 * (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω (m + 1)).part x =
            (decTrace hn enum d rMax s ω (m + 1)).part v).card ≤
        (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω m₁).part x =
            (decTrace hn enum d rMax s ω m₁).part v).card := by
        omega
      convert hres using 2

theorem decTrace_diam_le {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (hcard : Fintype.card V = n) (enum : V ≃ Fin n)
    {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    (hd_comm : ∀ t x y, d t x y = d t y x)
    (hd_tri : ∀ t x y z, d t x z ≤ d t x y + d t y z)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (ω : Fin n → Fin (K + 1)) (t : Fin (Q + 1)) (u v : V)
    (heq : (decTrace hn enum d rMax s ω (n * (t.val + 1))).part u =
      (decTrace hn enum d rMax s ω (n * (t.val + 1))).part v) :
    d t u v ≤ 2 * rMax := by
  have hinact : ∃ m : ℕ, n * t.val ≤ m ∧ m < n * (t.val + 1) ∧
      ¬ isActiveStep (d t) rMax (decTrace hn enum d rMax s ω m) := by
    by_contra hall
    push Not at hall
    have hstep_inc : ∀ j : ℕ, j ≤ n →
        (decTrace hn enum d rMax s ω (n * t.val)).nextId + j ≤
          (decTrace hn enum d rMax s ω (n * t.val + j)).nextId := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hlt : n * t.val + j < n * (t.val + 1) := by
          have : n * (t.val + 1) = n * t.val + n := by ring
          omega
        have hdiv : (n * t.val + j) / n = t.val := by
          have h1 : n * t.val + j = j + t.val * n := by ring
          rw [h1, Nat.add_mul_div_right j t.val hn, Nat.div_eq_of_lt (by omega : j < n), zero_add]
        have hact := hall (n * t.val + j) (by omega) hlt
        have hnext : (decTrace hn enum d rMax s ω (n * t.val + j + 1)).nextId =
            (decTrace hn enum d rMax s ω (n * t.val + j)).nextId + 1 := by
          rw [decTrace_succ]
          have hltQ : (n * t.val + j) / n < Q + 1 := by rw [hdiv]; exact t.isLt
          simp only [hltQ, ↓reduceDIte]
          have hfeq : (⟨(n * t.val + j) / n, hltQ⟩ : Fin (Q + 1)) = t := Fin.ext hdiv
          rw [hfeq]
          exact carveOneStep_nextId_of_active enum (d t) rMax s ω hact
        have hih := ih (by omega)
        have hassoc : n * t.val + (j + 1) = n * t.val + j + 1 := by omega
        rw [hassoc, hnext]
        omega
    have h0_inv := decTrace_inv hn enum hd_self hrMax hs hKs ω (n * t.val)
    have h1_le : 1 ≤ (decTrace hn enum d rMax s ω (n * t.val)).nextId := by
      have := h0_inv.2.2.1; omega
    have hn_bound := hstep_inc n le_rfl
    have hend_inv := decTrace_inv hn enum hd_self hrMax hs hKs ω (n * t.val + n)
    have hle_n := hend_inv.2.2.2
    omega
  obtain ⟨m, hm_ge, hm_lt, hnot_act⟩ := hinact
  have hfreeze : ∀ j : ℕ, m + j ≤ n * (t.val + 1) →
      decTrace hn enum d rMax s ω (m + j) = decTrace hn enum d rMax s ω m := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hprev := ih (by omega)
      have hdiv : (m + j) / n = t.val := by
        have hlt : m + j < n * (t.val + 1) := by omega
        have hge : n * t.val ≤ m + j := by omega
        have hrem : m + j = (m + j - n * t.val) + t.val * n := by
          have : t.val * n = n * t.val := mul_comm _ _
          omega
        have hlt_n : m + j - n * t.val < n := by
          have : n * (t.val + 1) = n * t.val + n := by ring
          omega
        rw [hrem, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hlt_n, zero_add]
      have hltQ : (m + j) / n < Q + 1 := by rw [hdiv]; exact t.isLt
      have hfeq : (⟨(m + j) / n, hltQ⟩ : Fin (Q + 1)) = t := Fin.ext hdiv
      have hadd : m + (j + 1) = (m + j) + 1 := by omega
      rw [hadd, decTrace_succ]
      simp only [hltQ, ↓reduceDIte, hfeq, hprev]
      exact carveOneStep_of_not_active enum (d t) rMax s ω hnot_act
  have hsame : decTrace hn enum d rMax s ω (n * (t.val + 1)) = decTrace hn enum d rMax s ω m := by
    have h := hfreeze (n * (t.val + 1) - m) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  rw [hsame] at heq
  by_contra hgt
  push Not at hgt
  have huv : u ≠ v := by
    intro h; subst h; rw [hd_self] at hgt; linarith
  have hinv := decTrace_inv hn enum hd_self hrMax hs hKs ω m
  have hnext_lt : (decTrace hn enum d rMax s ω m).nextId < n :=
    hinv.nextId_lt_of_two_in_cluster hcard huv heq
  have hspl_lt : (decTrace hn enum d rMax s ω m).splitsUsed < n := by
    have := hinv.2.2.1; omega
  have hlight := exists_lightCenter_of_diam_gt (hd_comm t) (hd_tri t) heq hgt
  exact hnot_act ⟨hlight, hnext_lt, hspl_lt⟩

/-! ### Prefix Independence and Supermartingale Edge-Cut Bound -/

theorem decTrace_prefix_agree {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) {ω₁ ω₂ : Fin n → Fin (K + 1)} {idx : ℕ}
    (hagree : ∀ j : Fin n, j.val < idx → ω₁ j = ω₂ j) :
    ∀ m : ℕ, (decTrace hn enum d rMax s ω₁ m).splitsUsed ≤ idx →
      decTrace hn enum d rMax s ω₁ m = decTrace hn enum d rMax s ω₂ m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    have hprev_le : (decTrace hn enum d rMax s ω₁ m).splitsUsed ≤ idx :=
      (decTrace_mono hn enum d rMax s ω₁ (Nat.le_succ m)).2.trans hle
    have hprev_eq := ih hprev_le
    simp_rw [decTrace_succ] at hle ⊢
    by_cases h : m / n < Q + 1
    · simp only [h, ↓reduceDIte] at hle ⊢
      rw [← hprev_eq]
      by_cases hact : isActiveStep (d ⟨m / n, h⟩) rMax (decTrace hn enum d rMax s ω₁ m)
      · have hspl := carveOneStep_splitsUsed_of_active enum (d ⟨m / n, h⟩) rMax s ω₁ hact
        have hlt : (decTrace hn enum d rMax s ω₁ m).splitsUsed < idx := by omega
        have hω : ω₁ ⟨(decTrace hn enum d rMax s ω₁ m).splitsUsed, hact.2.2⟩ =
            ω₂ ⟨(decTrace hn enum d rMax s ω₁ m).splitsUsed, hact.2.2⟩ :=
          hagree _ hlt
        unfold carveOneStep
        simp only [hact, ↓reduceDIte, hω]
        congr 1
        funext x
        split_ifs <;> rfl
      · rw [carveOneStep_of_not_active enum (d ⟨m / n, h⟩) rMax s ω₁ hact,
          carveOneStep_of_not_active enum (d ⟨m / n, h⟩) rMax s ω₂ hact]
    · simp only [h, ↓reduceDIte] at hle ⊢
      exact hprev_eq

/-- Split index `idx` executes at trace step `m` on tape `ω`. -/
def splitExecAt {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) (idx m : ℕ) : Prop :=
  ∃ h : m / n < Q + 1,
    (decTrace hn enum d rMax s ω m).splitsUsed = idx ∧
    isActiveStep (d ⟨m / n, h⟩) rMax (decTrace hn enum d rMax s ω m)

theorem splitExecAt_unique {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (ω : Fin n → Fin (K + 1)) {idx m₁ m₂ : ℕ}
    (h1 : splitExecAt hn enum d rMax s ω idx m₁)
    (h2 : splitExecAt hn enum d rMax s ω idx m₂) : m₁ = m₂ := by
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  obtain ⟨hd1, hsp1, hact1⟩ := h1
  obtain ⟨_, hsp2, _⟩ := h2
  have hinc : (decTrace hn enum d rMax s ω (m₁ + 1)).splitsUsed = idx + 1 := by
    rw [decTrace_succ]
    simp only [hd1, ↓reduceDIte]
    rw [carveOneStep_splitsUsed_of_active enum (d ⟨m₁ / n, hd1⟩) rMax s ω hact1, hsp1]
  have hge := (decTrace_mono hn enum d rMax s ω (show m₁ + 1 ≤ m₂ by omega)).2
  omega

theorem splitExecAt_congr_prefix {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) {ω₁ ω₂ : Fin n → Fin (K + 1)} {idx m : ℕ}
    (hagree : ∀ j : Fin n, j.val < idx → ω₁ j = ω₂ j)
    (h1 : splitExecAt hn enum d rMax s ω₁ idx m) :
    splitExecAt hn enum d rMax s ω₂ idx m ∧
    decTrace hn enum d rMax s ω₁ m = decTrace hn enum d rMax s ω₂ m := by
  obtain ⟨hd, hsp, hact⟩ := h1
  have hst : decTrace hn enum d rMax s ω₁ m = decTrace hn enum d rMax s ω₂ m :=
    decTrace_prefix_agree hn enum d rMax s hagree m hsp.le
  exact ⟨⟨hd, hst ▸ hsp, hst ▸ hact⟩, hst⟩

/-- Event `A_idx`: split `idx` executes before `bound` with `ω idx < K` and cuts `(u, v)`. -/
def edgeCutAt {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (bound : ℕ) (u v : V) (idx : Fin n) (ω : Fin n → Fin (K + 1)) : Prop :=
  (ω idx).val < K ∧
  ∃ m < bound, splitExecAt hn enum d rMax s ω idx.val m ∧
    (decTrace hn enum d rMax s ω m).part u = (decTrace hn enum d rMax s ω m).part v ∧
    (decTrace hn enum d rMax s ω (m + 1)).part u ≠ (decTrace hn enum d rMax s ω (m + 1)).part v

/-- Event `H_idx`: split `idx` executes before `bound` with `ω idx < K` and moves BOTH `u, v`
into the newly carved ball. -/
def edgeHalvedAt {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (bound : ℕ) (u v : V) (idx : Fin n) (ω : Fin n → Fin (K + 1)) : Prop :=
  (ω idx).val < K ∧
  ∃ m < bound, splitExecAt hn enum d rMax s ω idx.val m ∧
    (decTrace hn enum d rMax s ω m).part u = (decTrace hn enum d rMax s ω m).part v ∧
    (decTrace hn enum d rMax s ω (m + 1)).part u = (decTrace hn enum d rMax s ω (m + 1)).part v ∧
    (decTrace hn enum d rMax s ω (m + 1)).part u ≠ (decTrace hn enum d rMax s ω m).part u

theorem exists_edgeCutAt_or_cap {V : Type*} [Fintype V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) (d : Fin (Q + 1) → V → V → ℝ)
    (rMax s : ℝ) (bound : ℕ) (u v : V) (ω : Fin n → Fin (K + 1))
    (hne : (decTrace hn enum d rMax s ω bound).part u ≠
      (decTrace hn enum d rMax s ω bound).part v) :
    (∃ idx : Fin n, (ω idx).val = K) ∨
      ∃ idx : Fin n, edgeCutAt hn enum d rMax s bound u v idx ω := by
  by_cases hcap : ∃ idx : Fin n, (ω idx).val = K
  · exact Or.inl hcap
  · right
    push Not at hcap
    have hex_m : ∃ m < bound,
        (decTrace hn enum d rMax s ω m).part u = (decTrace hn enum d rMax s ω m).part v ∧
        (decTrace hn enum d rMax s ω (m + 1)).part u ≠
          (decTrace hn enum d rMax s ω (m + 1)).part v := by
      induction bound with
      | zero => exact absurd rfl hne
      | succ b ih =>
        by_cases hprev : (decTrace hn enum d rMax s ω b).part u =
            (decTrace hn enum d rMax s ω b).part v
        · exact ⟨b, Nat.lt_succ_self b, hprev, hne⟩
        · obtain ⟨m, hm, h1, h2⟩ := ih hprev
          exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    obtain ⟨m, hm, heq_m, hne_m1⟩ := hex_m
    have hact_pair : ∃ h : m / n < Q + 1,
        isActiveStep (d ⟨m / n, h⟩) rMax (decTrace hn enum d rMax s ω m) := by
      rw [decTrace_succ] at hne_m1
      split_ifs at hne_m1 with h
      · by_cases hact : isActiveStep (d ⟨m / n, h⟩) rMax (decTrace hn enum d rMax s ω m)
        · exact ⟨h, hact⟩
        · rw [carveOneStep_of_not_active enum (d ⟨m / n, h⟩) rMax s ω hact] at hne_m1
          exact absurd heq_m hne_m1
      · exact absurd heq_m hne_m1
    obtain ⟨hd, hact⟩ := hact_pair
    let idx : Fin n := ⟨(decTrace hn enum d rMax s ω m).splitsUsed, hact.2.2⟩
    have hltK : (ω idx).val < K := by
      have hle := Nat.lt_succ_iff.mp (ω idx).isLt
      have hneK := hcap idx
      omega
    exact ⟨idx, hltK, m, hm, ⟨hd, rfl, hact⟩, heq_m, hne_m1⟩

theorem card_edgeCutAt_or_halved_le {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (hcard : Fintype.card V = n) (enum : V ≃ Fin n)
    {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    {rMax s : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (bound : ℕ) (u v : V) (ω : Fin n → Fin (K + 1)) :
    (@Finset.filter (Fin n) (fun idx : Fin n ↦
      edgeCutAt hn enum d rMax s bound u v idx ω ∨
      edgeHalvedAt hn enum d rMax s bound u v idx ω)
      (Classical.decPred _) Finset.univ).card ≤ Nat.log 2 n + 1 := by
  classical
  let cutSet := Finset.univ.filter fun idx : Fin n ↦ edgeCutAt hn enum d rMax s bound u v idx ω
  let halfSet := Finset.univ.filter fun idx : Fin n ↦ edgeHalvedAt hn enum d rMax s bound u v idx ω
  have hcut_le : cutSet.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
    obtain ⟨_, m₁, _, hsp₁, heq₁, hne₁⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨_, m₂, _, hsp₂, heq₂, hne₂⟩ := (Finset.mem_filter.mp hj).2
    by_contra hne_ij
    have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne_ij (Fin.ext (hsp₁.2.1.symm.trans (hm ▸ hsp₂.2.1)))
    rcases lt_or_gt_of_ne hm_ne with hlt | hgt
    · exact hne₁ (decTrace_refines hn enum hd_self hrMax hs hKs ω
        (Nat.succ_le_of_lt hlt) u v heq₂)
    · exact hne₂ (decTrace_refines hn enum hd_self hrMax hs hKs ω
        (Nat.succ_le_of_lt hgt) u v heq₁)
  have hhalf_le : halfSet.card ≤ Nat.log 2 n := by
    let isHalfStep : ℕ → Prop := fun m ↦
      (decTrace hn enum d rMax s ω (m + 1)).part u ≠ (decTrace hn enum d rMax s ω m).part u
    have hpow : ∀ b : ℕ,
        (Finset.univ.filter fun x : V ↦
          (decTrace hn enum d rMax s ω b).part x = (decTrace hn enum d rMax s ω b).part u).card *
        2 ^ ((Finset.range b).filter isHalfStep).card ≤ n := by
      intro b
      induction b with
      | zero =>
        simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, mul_one]
        exact (Finset.card_filter_le _ _).trans (by simp [hcard])
      | succ b ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hstep : isHalfStep b
        · simp only [hstep, ↓reduceIte]
          have hnotmem : b ∉ (Finset.range b).filter isHalfStep := by simp
          rw [Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hhalf := decTrace_halves_on_change hn enum hd_self hrMax hs hKs ω
            (Nat.le_succ b) u hstep
          have hhalf' : 2 * (Finset.univ.filter fun x : V ↦
              (decTrace hn enum d rMax s ω (b + 1)).part x =
                (decTrace hn enum d rMax s ω (b + 1)).part u).card ≤
            (Finset.univ.filter fun x : V ↦
              (decTrace hn enum d rMax s ω b).part x =
                (decTrace hn enum d rMax s ω b).part u).card := by
            convert hhalf using 2
          have hmul : (Finset.univ.filter fun x : V ↦
              (decTrace hn enum d rMax s ω (b + 1)).part x =
                (decTrace hn enum d rMax s ω (b + 1)).part u).card *
              (2 ^ ((Finset.range b).filter isHalfStep).card * 2) =
            (2 * (Finset.univ.filter fun x : V ↦
              (decTrace hn enum d rMax s ω (b + 1)).part x =
                (decTrace hn enum d rMax s ω (b + 1)).part u).card) *
              2 ^ ((Finset.range b).filter isHalfStep).card := by ring
          rw [hmul]
          exact (Nat.mul_le_mul_right _ hhalf').trans ih
        · simp only [hstep, ↓reduceIte]
          have hsub : (Finset.univ.filter fun x : V ↦
                (decTrace hn enum d rMax s ω (b + 1)).part x =
                  (decTrace hn enum d rMax s ω (b + 1)).part u) ⊆
              Finset.univ.filter fun x : V ↦
                (decTrace hn enum d rMax s ω b).part x =
                  (decTrace hn enum d rMax s ω b).part u := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
              decTrace_refines hn enum hd_self hrMax hs hKs ω (Nat.le_succ b) x u
                (Finset.mem_filter.mp hx).2⟩
          exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans ih
    have hinj : halfSet.card ≤ ((Finset.range bound).filter isHalfStep).card := by
      have hchoose : ∀ idx ∈ halfSet,
          ∃ m ∈ (Finset.range bound).filter isHalfStep,
            splitExecAt hn enum d rMax s ω idx.val m := by
        intro idx hidx
        obtain ⟨_, m, hm, hsp, _, _, hchg⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hchg⟩, hsp⟩
      let f : Fin n → ℕ := fun idx ↦
        if h : idx ∈ halfSet then (hchoose idx h).choose else 0
      refine Finset.card_le_card_of_injOn f (fun idx hidx ↦ ?_) (fun i hi j hj heq ↦ ?_)
      · rw [Finset.mem_coe] at hidx ⊢
        simp only [f, hidx, ↓reduceDIte]
        exact (hchoose idx hidx).choose_spec.1
      · rw [Finset.mem_coe] at hi hj
        simp only [f, hi, hj, ↓reduceDIte] at heq
        have hsi := (hchoose i hi).choose_spec.2
        have hsj := (hchoose j hj).choose_spec.2
        rw [heq] at hsi
        exact Fin.ext (hsi.2.1.symm.trans hsj.2.1)
    have hu_in : 1 ≤ (Finset.univ.filter fun x : V ↦
        (decTrace hn enum d rMax s ω bound).part x =
          (decTrace hn enum d rMax s ω bound).part u).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    have h2le : 2 ^ ((Finset.range bound).filter isHalfStep).card ≤ n := by
      have := hpow bound
      nlinarith
    exact hinj.trans (Nat.le_log_of_pow_le one_lt_two h2le)
  have hsub_union : (Finset.univ.filter fun idx : Fin n ↦
        edgeCutAt hn enum d rMax s bound u v idx ω ∨
        edgeHalvedAt hn enum d rMax s bound u v idx ω) ⊆ cutSet ∪ halfSet := by
    intro idx hidx
    rcases (Finset.mem_filter.mp hidx).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, h2⟩)
  have hres : (Finset.univ.filter fun idx : Fin n ↦
        edgeCutAt hn enum d rMax s bound u v idx ω ∨
        edgeHalvedAt hn enum d rMax s bound u v idx ω).card ≤ Nat.log 2 n + 1 := by
    calc
      (Finset.univ.filter fun idx : Fin n ↦
          edgeCutAt hn enum d rMax s bound u v idx ω ∨
          edgeHalvedAt hn enum d rMax s bound u v idx ω).card
          ≤ (cutSet ∪ halfSet).card := Finset.card_le_card hsub_union
      _ ≤ cutSet.card + halfSet.card := Finset.card_union_le _ _
      _ ≤ Nat.log 2 n + 1 := by omega
  convert hres using 2
  ext idx; simp

private theorem pi_split_coord {n K : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (idx : Fin n) :
    Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) =
      (Cslib.Probability.PMF.pi
        (Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) idx
          (PMF.pure ⟨0, Nat.zero_lt_succ K⟩))).bind
      (fun base ↦ (truncGeomPMF K q hq0 hq1).map (fun k ↦ Function.update base idx k)) := by
  classical
  ext ω
  rw [PMF.bind_apply]
  simp_rw [PMF.map_apply]
  rw [Cslib.Probability.PMF.pi_apply]
  let base₀ : Fin n → Fin (K + 1) := Function.update ω idx ⟨0, Nat.zero_lt_succ K⟩
  rw [tsum_fintype, Finset.sum_eq_single base₀]
  · rw [tsum_fintype, Finset.sum_eq_single (ω idx)]
    · have hup : ω = Function.update base₀ idx (ω idx) := by
        funext j
        by_cases hj : j = idx
        · subst hj; simp [base₀]
        · simp [base₀, hj]
      simp only [show (ω = Function.update base₀ idx (ω idx)) ↔ True from iff_true_intro hup,
        ↓reduceIte, Cslib.Probability.PMF.pi_apply]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) idx
          (PMF.pure ⟨0, Nat.zero_lt_succ K⟩) i (base₀ i)) (Finset.mem_univ idx)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ truncGeomPMF K q hq0 hq1 (ω i)) (Finset.mem_univ idx)]
      have hix : Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) idx
          (PMF.pure ⟨0, Nat.zero_lt_succ K⟩) idx (base₀ idx) = 1 := by
        simp [base₀]
      rw [hix, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ idx := Finset.ne_of_mem_erase hj
      simp [base₀, hne]
    · intro k _ hk
      split_ifs with h
      · exact absurd (by have := congrFun h idx; simpa [base₀] using this.symm) hk
      · rfl
    · intro h; exact absurd (Finset.mem_univ (ω idx)) h
  · intro base _ hne
    by_cases h0 : base idx = ⟨0, Nat.zero_lt_succ K⟩
    · refine mul_eq_zero_of_right _ ?_
      rw [tsum_fintype]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with heq
      · exfalso
        apply hne
        funext j
        by_cases hj : j = idx
        · subst hj; simp [base₀, h0]
        · have := congrFun heq j
          simp only [base₀, Function.update_of_ne hj] at this ⊢
          exact this.symm
      · rfl
    · refine mul_eq_zero_of_left ?_ _
      rw [Cslib.Probability.PMF.pi_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ idx) ?_
      have h0' : base idx ≠ 0 := h0
      simp [PMF.pure_apply, h0']
  · intro h; exact absurd (Finset.mem_univ base₀) h

theorem edgeCutAt_prob_le {V : Type*} [Fintype V] [Nonempty V] {n K Q : ℕ}
    (hn : 0 < n) (enum : V ≃ Fin n) {d : Fin (Q + 1) → V → V → ℝ}
    (hd_self : ∀ t x, d t x x = 0)
    (hd_comm : ∀ t x y, d t x y = d t y x)
    (hd_tri : ∀ t x y z, d t x z ≤ d t x y + d t y z)
    (hd_mono : ∀ {t₁ t₂ : Fin (Q + 1)}, t₁ ≤ t₂ → ∀ x y, d t₁ x y ≤ d t₂ x y)
    {rMax s q : ℝ} (hrMax : 0 ≤ rMax) (hs : 0 < s) (hKs : (K : ℝ) * s = rMax)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : Fin (Q + 1)) (u v : V) {M : ℕ} (hM : d t u v < (M : ℝ) * s)
    (idx : Fin n) :
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
    let bound := n * (t.val + 1)
    pmfProb μ (edgeCutAt hn enum d rMax s bound u v idx) ≤
      (q * (M : ℝ)) * pmfProb μ (fun ω ↦
        edgeCutAt hn enum d rMax s bound u v idx ω ∨
        edgeHalvedAt hn enum d rMax s bound u v idx ω ∨
        (ω idx).val = K) := by
  classical
  dsimp only
  set μ := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
  set bound := n * (t.val + 1)
  have hpi := pi_split_coord (n := n) (K := K) hq0 hq1 idx
  have hμ_eq : μ = (Cslib.Probability.PMF.pi
      (Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) idx
        (PMF.pure ⟨0, Nat.zero_lt_succ K⟩))).bind
    (fun base ↦ (truncGeomPMF K q hq0 hq1).map (fun k ↦ Function.update base idx k)) := hpi
  rw [hμ_eq, pmfProb_bind, pmfProb_bind, ← pmfExpect_const_mul]
  refine pmfExpect_mono _ fun base ↦ ?_
  rw [pmfProb_map, pmfProb_map]
  have hagree : ∀ (k : Fin (K + 1)) (j : Fin n), j.val < idx.val →
      base j = Function.update base idx k j := by
    intro k j hlt
    have hne : j ≠ idx := fun h ↦ by subst h; exact lt_irrefl _ hlt
    simp [hne]
  by_cases hex : ∃ m < bound, splitExecAt hn enum d rMax s base idx.val m ∧
      (decTrace hn enum d rMax s base m).part u = (decTrace hn enum d rMax s base m).part v
  · obtain ⟨m₀, hm₀, hsp₀, heq₀⟩ := hex
    obtain ⟨hd₀, hspl₀, hact₀⟩ := hsp₀
    set st₀ := decTrace hn enum d rMax s base m₀
    set t' : Fin (Q + 1) := ⟨m₀ / n, hd₀⟩
    set z := chooseLightCenter enum (d t') st₀.part rMax hact₀.1
    have ht'_le : t' ≤ t := by
      have hlt : m₀ < (t.val + 1) * n := by rw [mul_comm]; exact hm₀
      have h1 : m₀ / n < t.val + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt)
      exact show m₀ / n ≤ t.val by omega
    by_cases hcz : st₀.part u = st₀.part z
    · have hcv : st₀.part v = st₀.part z := heq₀.symm.trans hcz
      have hstep_k : ∀ k : Fin (K + 1),
          decTrace hn enum d rMax s (Function.update base idx k) m₀ = st₀ ∧
          splitExecAt hn enum d rMax s (Function.update base idx k) idx.val m₀ ∧
          decTrace hn enum d rMax s (Function.update base idx k) (m₀ + 1) =
            carveOneStep enum (d t') rMax s (Function.update base idx k) st₀ := by
        intro k
        have hcongr := splitExecAt_congr_prefix hn enum d rMax s (hagree k) ⟨hd₀, hspl₀, hact₀⟩
        refine ⟨hcongr.2.symm, hcongr.1, ?_⟩
        rw [decTrace_succ]
        simp only [hd₀, ↓reduceDIte, hcongr.2.symm]
        rfl
      let dMin : ℝ := min (d t' z u) (d t' z v)
      let dMax : ℝ := max (d t' z u) (d t' z v)
      have hdMax_le : dMax ≤ dMin + d t u v := by
        have h1 : d t' z u ≤ d t' z v + d t u v := by
          have htri := hd_tri t' z v u
          have hmon := hd_mono ht'_le u v
          rw [hd_comm t' v u] at htri
          linarith
        have h2 : d t' z v ≤ d t' z u + d t u v := by
          have htri := hd_tri t' z u v
          have hmon := hd_mono ht'_le u v
          linarith
        dsimp only [dMax, dMin]
        rcases le_total (d t' z u) (d t' z v) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]; exact h2
        · rw [max_eq_left hle, min_eq_right hle]; exact h1
      let j₀ : ℕ := Nat.ceil (dMin / s)
      have hj₀_iff : ∀ k : ℕ, dMin ≤ (k : ℝ) * s ↔ j₀ ≤ k := by
        intro k
        rw [← div_le_iff₀ hs, Nat.ceil_le]
      have hnew_part_k : ∀ (k : Fin (K + 1)) (hk : k.val < K) (x : V),
          st₀.part x = st₀.part z →
          (decTrace hn enum d rMax s (Function.update base idx k) (m₀ + 1)).part x =
            if d t' z x ≤ (k.val : ℝ) * s then ⟨st₀.nextId, hact₀.2.1⟩ else st₀.part z := by
        intro k hk x hx
        rw [(hstep_k k).2.2, carveOneStep_part_of_active enum (d t') rMax s _ hact₀ x]
        dsimp only
        have hidx_eq : (⟨st₀.splitsUsed, hact₀.2.2⟩ : Fin n) = idx := Fin.ext hspl₀
        simp only [hidx_eq, Function.update_self, carveRad_of_lt hk]
        change (if st₀.part x = st₀.part z ∧ d t' z x ≤ (k.val : ℝ) * s then
            ⟨st₀.nextId, hact₀.2.1⟩ else st₀.part x) = _
        simp only [hx, true_and]
      by_cases hj₀K : j₀ ≤ K
      · have himp_cut : ∀ k : Fin (K + 1),
            edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k) →
            j₀ ≤ k.val ∧ k.val < min K (j₀ + M) := by
          intro k ⟨hk_lt, m, _, hsp_m, _, hne_m⟩
          simp only [Function.update_self] at hk_lt
          have hm_eq : m = m₀ := splitExecAt_unique hn enum d rMax s
            (Function.update base idx k) hsp_m (hstep_k k).2.1
          subst hm_eq
          rw [hnew_part_k k hk_lt u hcz, hnew_part_k k hk_lt v hcv] at hne_m
          have hge_j₀ : j₀ ≤ k.val := by
            rw [← hj₀_iff]
            by_contra hlt_min
            push Not at hlt_min
            have h1 : ¬ d t' z u ≤ (k.val : ℝ) * s :=
              not_le.mpr (lt_of_lt_of_le hlt_min (min_le_left _ _))
            have h2 : ¬ d t' z v ≤ (k.val : ℝ) * s :=
              not_le.mpr (lt_of_lt_of_le hlt_min (min_le_right _ _))
            simp only [h1, h2, ↓reduceIte] at hne_m
            exact hne_m rfl
          refine ⟨hge_j₀, lt_min hk_lt ?_⟩
          by_contra hge_M
          push Not at hge_M
          have hj₀_ge : dMin ≤ (j₀ : ℝ) * s := (hj₀_iff j₀).mpr le_rfl
          have hk_ge : ((j₀ : ℝ) + (M : ℝ)) * s ≤ (k.val : ℝ) * s := by
            have : (j₀ : ℝ) + (M : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hge_M
            exact mul_le_mul_of_nonneg_right this hs.le
          have hdMax_lt : dMax ≤ (k.val : ℝ) * s := by nlinarith
          have h1 : d t' z u ≤ (k.val : ℝ) * s := (le_max_left _ _).trans hdMax_lt
          have h2 : d t' z v ≤ (k.val : ℝ) * s := (le_max_right _ _).trans hdMax_lt
          simp only [h1, h2, ↓reduceIte] at hne_m
          exact hne_m rfl
        have himp_tail : ∀ k : Fin (K + 1), j₀ ≤ k.val →
            edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k) ∨
            edgeHalvedAt hn enum d rMax s bound u v idx (Function.update base idx k) ∨
            (Function.update base idx k idx).val = K := by
          intro k hge
          by_cases hkK : k.val = K
          · right; right; simp [hkK]
          · have hk_lt : k.val < K := by have := Nat.lt_succ_iff.mp k.isLt; omega
            have hmin_le : dMin ≤ (k.val : ℝ) * s := (hj₀_iff k.val).mpr hge
            have hpu := hnew_part_k k hk_lt u hcz
            have hpv := hnew_part_k k hk_lt v hcv
            have hst_eq := (hstep_k k).1
            have hsp_k := (hstep_k k).2.1
            by_cases hsame :
                (decTrace hn enum d rMax s (Function.update base idx k) (m₀ + 1)).part u =
                (decTrace hn enum d rMax s (Function.update base idx k) (m₀ + 1)).part v
            · right; left
              refine ⟨by simp [hk_lt], m₀, hm₀, hsp_k, by rw [hst_eq]; exact heq₀, hsame, ?_⟩
              have hinv₀ := decTrace_inv hn enum hd_self hrMax hs hKs base m₀
              have hne_id : (⟨st₀.nextId, hact₀.2.1⟩ : Fin n) ≠ st₀.part z := by
                intro heq
                have hval := congrArg Fin.val heq
                have hlt : (st₀.part z).val < st₀.nextId := hinv₀.2.1 z
                simp at hval; omega
              have hboth : d t' z u ≤ (k.val : ℝ) * s ∧ d t' z v ≤ (k.val : ℝ) * s := by
                rw [hpu, hpv] at hsame
                rcases min_cases (d t' z u) (d t' z v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
                · have hu_in : d t' z u ≤ (k.val : ℝ) * s := hmin ▸ hmin_le
                  simp only [hu_in, ↓reduceIte] at hsame
                  by_cases hv_in : d t' z v ≤ (k.val : ℝ) * s
                  · exact ⟨hu_in, hv_in⟩
                  · simp only [hv_in, ↓reduceIte] at hsame
                    exact absurd hsame hne_id
                · have hv_in : d t' z v ≤ (k.val : ℝ) * s := hmin ▸ hmin_le
                  simp only [hv_in, ↓reduceIte] at hsame
                  by_cases hu_in : d t' z u ≤ (k.val : ℝ) * s
                  · exact ⟨hu_in, hv_in⟩
                  · simp only [hu_in, ↓reduceIte] at hsame
                    exact absurd hsame.symm hne_id
              rw [hpu, hst_eq, hcz]
              simp only [hboth.1, ↓reduceIte]
              exact hne_id
            · left
              exact ⟨by simp [hk_lt], m₀, hm₀, hsp_k, by rw [hst_eq]; exact heq₀, hsame⟩
        calc
          pmfProb (truncGeomPMF K q hq0 hq1)
              (fun k ↦ edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k))
              ≤ pmfProb (truncGeomPMF K q hq0 hq1)
                  (fun k ↦ j₀ ≤ k.val ∧ k.val < min K (j₀ + M)) := pmfProb_mono _ himp_cut
          _ ≤ (1 - q) ^ j₀ * (q * (M : ℝ)) := truncGeomPMF_interval_le K q hq0 hq1 hj₀K
          _ = (q * (M : ℝ)) * pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ j₀ ≤ k.val) := by
                rw [truncGeomPMF_tail_eq K q hq0 hq1 hj₀K]; ring
          _ ≤ (q * (M : ℝ)) * pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦
                edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k) ∨
                edgeHalvedAt hn enum d rMax s bound u v idx (Function.update base idx k) ∨
                (Function.update base idx k idx).val = K) :=
                mul_le_mul_of_nonneg_left (pmfProb_mono _ himp_tail) (by positivity)
      · have hp0 : pmfProb (truncGeomPMF K q hq0 hq1)
            (fun k ↦ edgeCutAt hn enum d rMax s bound u v idx
              (Function.update base idx k)) = 0 := by
          refine pmfProb_eq_zero_of_forall_not _ fun k _ ⟨hk_lt, m, _, hsp_m, _, hne_m⟩ ↦ ?_
          simp only [Function.update_self] at hk_lt
          have hm_eq : m = m₀ := splitExecAt_unique hn enum d rMax s
            (Function.update base idx k) hsp_m (hstep_k k).2.1
          subst hm_eq
          have hlt_min : (k.val : ℝ) * s < dMin := by
            by_contra hge
            push Not at hge
            have := (hj₀_iff k.val).mp hge
            omega
          have h1 : ¬ d t' z u ≤ (k.val : ℝ) * s :=
            not_le.mpr (lt_of_lt_of_le hlt_min (min_le_left _ _))
          have h2 : ¬ d t' z v ≤ (k.val : ℝ) * s :=
            not_le.mpr (lt_of_lt_of_le hlt_min (min_le_right _ _))
          rw [hnew_part_k k hk_lt u hcz, hnew_part_k k hk_lt v hcv] at hne_m
          simp only [h1, h2, ↓reduceIte] at hne_m
          exact hne_m rfl
        rw [hp0]
        exact mul_nonneg (mul_nonneg hq0 (Nat.cast_nonneg M)) (pmfProb_nonneg _ _)
    · have hp0 : pmfProb (truncGeomPMF K q hq0 hq1)
          (fun k ↦ edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k)) = 0 := by
        refine pmfProb_eq_zero_of_forall_not _ fun k _ ⟨_, m, _, hsp_m, _, hne_m⟩ ↦ ?_
        have hcongr := splitExecAt_congr_prefix hn enum d rMax s (hagree k) ⟨hd₀, hspl₀, hact₀⟩
        have hm_eq : m = m₀ := splitExecAt_unique hn enum d rMax s
          (Function.update base idx k) hsp_m hcongr.1
        subst m
        have hcv : st₀.part v ≠ st₀.part z := fun h ↦ hcz (heq₀.trans h)
        have hnext : decTrace hn enum d rMax s (Function.update base idx k) (m₀ + 1) =
            carveOneStep enum (d t') rMax s (Function.update base idx k) st₀ := by
          rw [decTrace_succ]
          simp only [hd₀, ↓reduceDIte, hcongr.2.symm]
          rfl
        rw [hnext, carveOneStep_part_of_active enum (d t') rMax s _ hact₀ u,
          carveOneStep_part_of_active enum (d t') rMax s _ hact₀ v] at hne_m
        dsimp only at hne_m
        split_ifs at hne_m with hu hv₁ hv₂
        · exact absurd hu.1 hcz
        · exact absurd hu.1 hcz
        · exact absurd hv₂.1 hcv
        · exact hne_m heq₀
      rw [hp0]
      exact mul_nonneg (mul_nonneg hq0 (Nat.cast_nonneg M)) (pmfProb_nonneg _ _)
  · have hp0 : pmfProb (truncGeomPMF K q hq0 hq1)
        (fun k ↦ edgeCutAt hn enum d rMax s bound u v idx (Function.update base idx k)) = 0 := by
      refine pmfProb_eq_zero_of_forall_not _ fun k _ ⟨_, m, hm, hsp_m, heq_m, _⟩ ↦ ?_
      have hagree' : ∀ j : Fin n, j.val < idx.val → Function.update base idx k j = base j :=
        fun j hlt ↦ (hagree k j hlt).symm
      have hcongr := splitExecAt_congr_prefix hn enum d rMax s hagree' hsp_m
      exact hex ⟨m, hm, hcongr.1, by rwa [← hcongr.2]⟩
    rw [hp0]
    exact mul_nonneg (mul_nonneg hq0 (Nat.cast_nonneg M)) (pmfProb_nonneg _ _)

end Papers.arxiv_2406_17210
