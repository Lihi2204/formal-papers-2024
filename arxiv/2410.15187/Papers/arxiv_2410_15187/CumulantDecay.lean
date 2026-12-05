module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.Defs
public import Papers.arxiv_2410_15187.PartitionMatrix

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cumulant Decay via Bipartite Incidence Forests and Boundary `L²` Decay (`arXiv:2410.15187v1`)

Implements the unified bipartite incidence spanning-forest rank lemma over `ZMod T`, the
`O(T^{-(r-1)})` joint cumulant decay for signed/conjugated polyspectral mean estimators
(`norm_complexJointCumulant_polyspectralMeanEst_le`), vanishing of order `r ≥ 3` scaled real
cumulants (`tendsto_diagCumulant_sqrt_mul_re_polyspectralMeanEst_zero`), and the `O(T^{-2})`
`L²` decay of `Im(\widehat{M_g(f_k)})` (`exists_bound_integral_im_polyspectralMeanEst_sq`,
`tendsto_measureReal_abs_im_sqrt_polyspectralMeanEst`), under standard Lean axioms.

## Source correspondence
* `bj-template.tex`, Section 3.2 (`\label{theo1}`) and
  Section 7.4 (`\label{proof:theorem1}`).

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Bipartite Incidence Graph, Peelable Forests, and `ZMod T` Rank Bound -/
section IncidenceRank
private abbrev GridCell (r k : ℕ) := Fin r × Fin (k + 1)
private abbrev GridPart (r k : ℕ) := Finpartition (univ : Finset (GridCell r k))
private noncomputable abbrev fGrid (T k : ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
private abbrev rectRow (r k : ℕ) := rectRowFinpartition r (k + 1) (Nat.succ_pos k)

/-- Edges of `Fin r × Fin (k + 1)` incident to vertex `v : Fin r ⊕ ν.parts` (row or block). -/
def incidentEdges {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))) :
    Fin r ⊕ ν.parts → Finset (Fin r × Fin (k + 1))
  | Sum.inl a => univ.filter fun e ↦ e.1 = a
  | Sum.inr B => B.1
theorem incidentEdges_inl {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (a : Fin r) : incidentEdges ν (Sum.inl a) = univ.filter fun e ↦ e.1 = a := rfl
theorem incidentEdges_inr {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (B : ν.parts) : incidentEdges ν (Sum.inr B) = B.1 := rfl
theorem mem_incidentEdges_iff {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    {v : Fin r ⊕ ν.parts} {e : Fin r × Fin (k + 1)} : e ∈ incidentEdges ν v ↔
      v = Sum.inl e.1 ∨ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ := by
  rcases v with a | B; · simp [incidentEdges_inl, eq_comm]
  simp only [incidentEdges_inr, Sum.inr.injEq, Subtype.ext_iff, reduceCtorEq, false_or]
  exact ⟨fun h ↦ (ν.part_eq_of_mem B.2 h).symm, fun h ↦ h ▸ ν.mem_part_self.mpr (mem_univ e)⟩

/-- Bipartite incidence graph on `Fin r ⊕ ν.parts` induced by allowed edges `E_avail`. -/
def incidenceGraph {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (E_avail : Finset (Fin r × Fin (k + 1))) : SimpleGraph (Fin r ⊕ ν.parts) where
  Adj u v := ∃ e ∈ E_avail, (u = Sum.inl e.1 ∧ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr
    (mem_univ e)⟩) ∨ (v = Sum.inl e.1 ∧ u = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.elim (fun h ↦ Sum.inl_ne_inr (h.1.symm.trans h.2))
    (fun h ↦ Sum.inl_ne_inr (h.1.symm.trans h.2))⟩
theorem incidenceGraph_adj_iff {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (E_avail : Finset (Fin r × Fin (k + 1))) (u v : Fin r ⊕ ν.parts) :
    (incidenceGraph ν E_avail).Adj u v ↔ ∃ e ∈ E_avail,
      (u = Sum.inl e.1 ∧ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩) ∨
      (v = Sum.inl e.1 ∧ u = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩) := Iff.rfl

/-- Inductive spanning-forest peeling chain from root frontier `C` over `E_avail`. -/
def IsPeelList {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (E_avail : Finset (Fin r × Fin (k + 1))) :
    Finset (Fin r ⊕ ν.parts) → List ((Fin r ⊕ ν.parts) × (Fin r × Fin (k + 1))) → Prop
  | C, [] => C = univ
  | C, (v, e) :: rest => v ∉ C ∧ e ∈ E_avail ∧
    ((v = Sum.inl e.1 ∧ Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∈ C) ∨
     (v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∧ Sum.inl e.1 ∈ C)) ∧
    IsPeelList ν E_avail (insert v C) rest
theorem isPeelList_nil_iff {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (E_avail : Finset (Fin r × Fin (k + 1))) (C : Finset (Fin r ⊕ ν.parts)) :
    IsPeelList ν E_avail C [] ↔ C = univ := Iff.rfl
theorem isPeelList_cons_iff {r k : ℕ} (ν : Finpartition (univ : Finset (Fin r × Fin (k + 1))))
    (E_avail : Finset (Fin r × Fin (k + 1))) (C : Finset (Fin r ⊕ ν.parts)) (v : Fin r ⊕ ν.parts)
    (e : Fin r × Fin (k + 1)) (rest : List ((Fin r ⊕ ν.parts) × (Fin r × Fin (k + 1)))) :
    IsPeelList ν E_avail C ((v, e) :: rest) ↔ v ∉ C ∧ e ∈ E_avail ∧
      ((v = Sum.inl e.1 ∧ Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∈ C) ∨
       (v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∧ Sum.inl e.1 ∈ C)) ∧
      IsPeelList ν E_avail (insert v C) rest := Iff.rfl

/-- Existence of a peelable spanning forest list from any nonempty frontier of a connected
incidence graph. -/
theorem exists_peelList_of_connected {r k : ℕ}
    {ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))}
    {E_avail : Finset (Fin r × Fin (k + 1))} (hconn : (incidenceGraph ν E_avail).Connected)
    (C₀ : Finset (Fin r ⊕ ν.parts)) (hC₀ : C₀.Nonempty) :
    ∃ L, IsPeelList ν E_avail C₀ L ∧ L.length = Fintype.card (Fin r ⊕ ν.parts) - C₀.card := by
  suffices ∀ n (C : Finset (Fin r ⊕ ν.parts)), C.Nonempty → Fintype.card (Fin r ⊕ ν.parts) -
      C.card = n → ∃ L, IsPeelList ν E_avail C L ∧ L.length = n from this _ C₀ hC₀ rfl
  intro n; induction n with
  | zero => intro C _ hC; exact ⟨[], eq_univ_of_card _ ((card_le_univ C).antisymm (by omega)), rfl⟩
  | succ m ih =>
    intro C ⟨x, hx⟩ hCm; have hCu : C ≠ univ := fun h ↦ by rw [h, card_univ] at hCm; omega
    obtain ⟨y, hy⟩ := exists_of_ssubset (ssubset_univ_iff.mpr hCu)
    have hstep : ∀ {u v}, (incidenceGraph ν E_avail).Walk u v → u ∈ C → v ∉ C → ∃ v ∉ C,
        ∃ e ∈ E_avail, (v = Sum.inl e.1 ∧ Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∈ C)
        ∨ (v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∧ Sum.inl e.1 ∈ C) := by
      intro u v p; induction p with
      | nil => exact absurd
      | @cons _ z _ hadj _ ihp =>
        intro hu hnv; by_cases hz : z ∈ C; · exact ihp hz hnv
        rcases (incidenceGraph_adj_iff _ _ _ _).mp hadj with ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        exacts [⟨z, hz, e, he, .inr ⟨h₂, h₁ ▸ hu⟩⟩, ⟨z, hz, e, he, .inl ⟨h₁, h₂ ▸ hu⟩⟩]
    obtain ⟨v, hv, e, he, hs⟩ := hstep (hconn x y).some hx hy.2
    obtain ⟨L, hL, hl⟩ := ih (insert v C) (insert_nonempty v C)
      (by have := card_insert_of_notMem hv; omega)
    exact ⟨(v, e) :: L, ⟨hv, he, hs, hL⟩, by simp [hl]⟩
private lemma peelList_nodup_and_subset {r k : ℕ} {ν : GridPart r k} {E : Finset (GridCell r k)} :
    ∀ {C : Finset (Fin r ⊕ ν.parts)} {L : List ((Fin r ⊕ ν.parts) × GridCell r k)},
    IsPeelList ν E C L → (L.map Prod.snd).Nodup ∧ (L.map Prod.snd).toFinset ⊆ E ∧
      ∀ p ∈ L, p.1 ∉ C ∧ p.2 ∈ incidentEdges ν p.1
  | _, [], _ => by simp
  | C, (v, e) :: rest, ⟨hvC, he, hs, hrest⟩ => by
    obtain ⟨hnd, hsub, hvnot⟩ := peelList_nodup_and_subset hrest
    have he_not : e ∉ rest.map Prod.snd := fun hm ↦ by
      obtain ⟨⟨v', e'⟩, hp, hee'⟩ := List.mem_map.mp hm; obtain ⟨hv', hi⟩ := hvnot _ hp
      dsimp only at hee' hv' hi; subst hee'
      rcases (mem_incidentEdges_iff ν).mp hi with hi' | hi' <;>
        rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rw [hi', ← hs1] at hv'; exact hv' (mem_insert_self _ _)
      · rw [hi'] at hv'; exact hv' (mem_insert_of_mem hs2)
      · rw [hi'] at hv'; exact hv' (mem_insert_of_mem hs2)
      · rw [hi', ← hs1] at hv'; exact hv' (mem_insert_self _ _)
    refine ⟨List.nodup_cons.mpr ⟨he_not, hnd⟩, ?_, fun q hq ↦ (List.mem_cons.mp hq).elim
      (fun hq ↦ hq ▸ ⟨hvC, (mem_incidentEdges_iff ν).mpr (hs.elim (.inl ·.1) (.inr ·.1))⟩)
      fun hq ↦ ⟨fun hqC ↦ (hvnot q hq).1 (mem_insert_of_mem hqC), (hvnot q hq).2⟩⟩
    simpa [List.toFinset_cons] using insert_subset_iff.mpr ⟨he, hsub⟩

/-- Indecomposability of `ν` relative to `rectRowFinpartition` yields connectivity of
`incidenceGraph ν univ`. -/
theorem connected_incidenceGraph_univ {r k : ℕ} (hr : 0 < r)
    {ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))}
    (hind : IsIndecomposablePartition (rectRowFinpartition r (k + 1) (Nat.succ_pos k)) ν) :
    (incidenceGraph ν univ).Connected := by
  let ρ := rectRow r k
  let rowPart (a : Fin r) : ρ.parts := ⟨univ.map ⟨(a, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩,
    rectRowFinpartition_parts r (k + 1) (Nat.succ_pos k) ▸ mem_image_of_mem _ (mem_univ _)⟩
  have hadj (a : Fin r) (B : ν.parts) {e : GridCell r k} (heB : e ∈ B.1) (hea : e.1 = a) :
      (incidenceGraph ν univ).Adj (Sum.inl a) (Sum.inr B) := ⟨e, mem_univ _, .inl
    ⟨congrArg _ hea.symm, congrArg _ (Subtype.ext (ν.part_eq_of_mem B.2 heB).symm)⟩⟩
  have hcr := (isIndecomposablePartition_iff_connected_partitionRowGraph
    ⟨(⟨0, hr⟩, 0), mem_univ _⟩ ρ ν).mp hind
  have hwalk : ∀ {u v : ρ.parts}, (partitionRowGraph ρ ν).Walk u v → ∀ a b : Fin r, u = rowPart a
      → v = rowPart b → (incidenceGraph ν univ).Reachable (Sum.inl a) (Sum.inl b) := by
    intro u v w; induction w with
    | @nil _ =>
      intro a b ha hb; obtain ⟨_, _, hj⟩ := Finset.mem_map.mp (show (a, (0 : Fin _)) ∈
        (rowPart b).1 from ha.symm.trans hb ▸ Finset.mem_map.mpr ⟨0, mem_univ _, rfl⟩)
      rw [(Prod.mk.inj hj).1]
    | @cons _ z _ hadj' _ ih =>
      intro a b ha hb; let zs := z.1; have hz2 : zs ∈ (rectRow r k).parts := z.2
      rw [rectRowFinpartition_parts] at hz2; obtain ⟨c, _, hc⟩ := mem_image.mp hz2
      have hzc : z = rowPart c := Subtype.ext hc.symm; rw [ha, hzc, partitionRowGraph_adj] at hadj'
      obtain ⟨_, B, hB, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := hadj'; rw [mem_inter] at he₁ he₂
      obtain ⟨_, _, h₁⟩ := Finset.mem_map.mp he₁.2; obtain ⟨_, _, h₂⟩ := Finset.mem_map.mp he₂.2
      exact ((hadj a ⟨B, hB⟩ he₁.1 (congrArg Prod.fst h₁).symm).reachable.trans (hadj c ⟨B, hB⟩
        he₂.1 (congrArg Prod.fst h₂).symm).reachable.symm).trans (ih c b hzc hb)
  have hreach : ∀ x : Fin r ⊕ ν.parts, (incidenceGraph ν univ).Reachable (Sum.inl ⟨0, hr⟩) x
    | Sum.inl a => hwalk (hcr (rowPart ⟨0, hr⟩) (rowPart a)).some ⟨0, hr⟩ a rfl rfl
    | Sum.inr B => let ⟨e, heB⟩ := ν.nonempty_of_mem_parts B.2; (hwalk (hcr (rowPart ⟨0, hr⟩)
        (rowPart e.1)).some ⟨0, hr⟩ e.1 rfl rfl).trans (hadj e.1 B heB rfl).reachable
  have : Nonempty (Fin r ⊕ ν.parts) := ⟨Sum.inl ⟨0, hr⟩⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- For `r = 2`, if every block of `ν` meets both rows `0` and `1`, deleting `(0, j₀.castSucc)`
preserves connectivity of `incidenceGraph ν`. -/
theorem connected_incidenceGraph_erase {k : ℕ} (j₀ : Fin k)
    {ν : Finpartition (univ : Finset (Fin 2 × Fin (k + 1)))}
    (hmix : ∀ B ∈ ν.parts, (∃ e ∈ B, e.1 = 0) ∧ (∃ e ∈ B, e.1 = 1)) :
    (incidenceGraph ν (univ.erase (0, j₀.castSucc))).Connected := by
  let E_av := (univ : Finset (GridCell 2 k)).erase (0, j₀.castSucc)
  have hadj₁ (B : ν.parts) : (incidenceGraph ν E_av).Adj (Sum.inl 1) (Sum.inr B) :=
    let ⟨e, heB, he1⟩ := (hmix B.1 B.2).2; ⟨e, mem_erase.mpr ⟨fun h ↦ by simp [h] at he1,
      mem_univ _⟩, .inl ⟨congrArg _ he1.symm, congrArg _ (Subtype.ext
        (ν.part_eq_of_mem B.2 heB).symm)⟩⟩
  have hadj₀ : (incidenceGraph ν E_av).Adj (Sum.inl 0) (Sum.inr ⟨ν.part (0, Fin.last k),
      ν.part_mem.mpr (mem_univ _)⟩) := ⟨(0, Fin.last k), mem_erase.mpr
    ⟨fun h ↦ (Fin.castSucc_lt_last j₀).ne (congrArg Prod.snd h).symm, mem_univ _⟩, .inl ⟨rfl, rfl⟩⟩
  have hreach : ∀ x : Fin 2 ⊕ ν.parts, (incidenceGraph ν E_av).Reachable (Sum.inl 1) x
    | Sum.inl a => by fin_cases a; exacts [(hadj₁ _).reachable.trans hadj₀.reachable.symm, .refl _]
    | Sum.inr B => (hadj₁ B).reachable
  have : Nonempty (Fin 2 ⊕ ν.parts) := ⟨Sum.inl 1⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Peelable-forest rank vanishing over `ZMod T`: any `ZMod T`-valued edge function supported
inside the peeled forest whose row and block sums vanish outside root frontier `C` is `0`. -/
theorem zmod_eq_zero_of_isPeelList {r k T : ℕ}
    {ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))}
    {E_avail : Finset (Fin r × Fin (k + 1))} :
    ∀ {C : Finset (Fin r ⊕ ν.parts)} {L : List ((Fin r ⊕ ν.parts) × (Fin r × Fin (k + 1)))}
      (z : (Fin r × Fin (k + 1)) → ZMod T), IsPeelList ν E_avail C L →
      (∀ v ∉ C, ∑ e ∈ incidentEdges ν v, z e = 0) →
      (∀ e ∉ (L.map Prod.snd).toFinset, z e = 0) → ∀ e, z e = 0
  | _, [], z, _, _, hz => fun e ↦ hz e (by simp)
  | C, (v, e₀) :: rest, z, ⟨hvC, _, hs, hrest⟩, hv0, he0 => by
    let z' := Function.update z e₀ 0
    have hv' : ∀ v' ∉ insert v C, ∑ e ∈ incidentEdges ν v', z' e = 0 := fun v' hv' ↦ by
      have hne : e₀ ∉ incidentEdges ν v' := fun hi ↦ by
        rcases (mem_incidentEdges_iff ν).mp hi with rfl | rfl <;>
          rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [hv' (mem_insert_self _ _), hv' (mem_insert_of_mem h),
          hv' (mem_insert_of_mem h), hv' (mem_insert_self _ _)]
      rw [sum_congr rfl fun e he ↦ Function.update_of_ne (by rintro rfl; exact hne he) 0 z]
      exact hv0 v' fun h ↦ hv' (mem_insert_of_mem h)
    have hzne : ∀ e, e ≠ e₀ → z e = 0 := fun e h ↦ by
      simpa [z', h] using zmod_eq_zero_of_isPeelList z' hrest hv' (fun x hx ↦ if hxe : x = e₀ then
        by simp [z', hxe] else (Function.update_of_ne hxe 0 z).trans (he0 x fun hm ↦ hx (by
          simpa [hxe] using hm))) e
    have hvs := hv0 v hvC; rw [← add_sum_erase (incidentEdges ν v) z ((mem_incidentEdges_iff ν).mpr
      (hs.elim (.inl ·.1) (.inr ·.1))), sum_eq_zero fun e he ↦ hzne e (ne_of_mem_erase he),
      add_zero] at hvs; exact fun e ↦ if h : e = e₀ then h ▸ hvs else hzne e h

/-- Signed augmented angular frequency `(±1) * zeroSumAugment (θ a) j` on cell `(a, j)`. -/
def signedFreq {r k : ℕ} (sgn : Fin r → Bool) (θ : Fin r → Fin k → ℝ)
    (e : Fin r × Fin (k + 1)) : ℝ := (if sgn e.1 then -1 else 1) * zeroSumAugment (θ e.1) e.2
theorem signedFreq_def {r k : ℕ} (sgn : Fin r → Bool) (θ : Fin r → Fin k → ℝ)
    (e : Fin r × Fin (k + 1)) :
    signedFreq sgn θ e = (if sgn e.1 then -1 else 1) * zeroSumAugment (θ e.1) e.2 := rfl
/-- `ZMod T`-valued signed Fourier-grid edge weight for `θ : Fin r → Fin k → ℝ`. -/
noncomputable def signedGridZMod {r k : ℕ} (T : ℕ) (sgn : Fin r → Bool) (θ : Fin r → Fin k → ℝ)
    (e : Fin r × Fin (k + 1)) : ZMod T := (if sgn e.1 then (-1 : ZMod T) else 1) *
  (Int.floor (zeroSumAugment (θ e.1) e.2 * (T : ℝ) / (2 * Real.pi)) : ZMod T)
theorem signedGridZMod_def {r k : ℕ} (T : ℕ) (sgn : Fin r → Bool) (θ : Fin r → Fin k → ℝ)
    (e : Fin r × Fin (k + 1)) : signedGridZMod T sgn θ e = (if sgn e.1 then (-1 : ZMod T) else 1) *
      (Int.floor (zeroSumAugment (θ e.1) e.2 * (T : ℝ) / (2 * Real.pi)) : ZMod T) := rfl
private lemma zeroSumAugment_mem_fGrid_eq {k T : ℕ} (hT : 1 ≤ T) {θ : Fin k → ℝ}
    (hθ : θ ∈ fGrid T k) : ∃ ℓ : Fin k → fourierGridIdx T,
      (∀ j, θ j = angularFourierFreq T (ℓ j).1) ∧
      (∀ j, ⌊zeroSumAugment θ j.castSucc * T / (2 * Real.pi)⌋ = (ℓ j).1) ∧
      ⌊zeroSumAugment θ (Fin.last k) * T / (2 * Real.pi)⌋ = -∑ j, (ℓ j).1 ∧
      ∀ j, zeroSumAugment θ j =
        2 * Real.pi * ((⌊zeroSumAugment θ j * T / (2 * Real.pi)⌋ : ℤ) : ℝ) / T := by
  have h1 (j : Fin k) : ∃ ℓ : fourierGridIdx T, θ j = angularFourierFreq T ℓ.1 :=
    let ⟨ℓ, hℓ, hE⟩ := mem_image.mp (angularFourierGrid_def T ▸ Fintype.mem_piFinset.mp hθ j)
    ⟨⟨ℓ, hℓ⟩, hE.symm⟩
  choose ℓ hℓ using h1; have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₀ (m : ℤ) : ⌊2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi)⌋ = m := by
    rw [show 2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi) = m by
      field_simp [hT_ne, Real.two_pi_pos.ne'], Int.floor_intCast]
  have hcast j : zeroSumAugment θ j.castSucc = 2 * Real.pi * ((ℓ j).1 : ℝ) / T := by
    rw [zeroSumAugment_castSucc, hℓ j, angularFourierFreq_def]
  have hlast : zeroSumAugment θ (Fin.last k) = 2 * Real.pi * ((-∑ j, (ℓ j).1 : ℤ) : ℝ) / T := by
    rw [zeroSumAugment_last, sum_congr rfl fun j _ ↦ hℓ j]; simp_rw [angularFourierFreq_def,
      ← sum_div, ← mul_sum]; push_cast; ring
  exact ⟨ℓ, hℓ, fun j ↦ by rw [hcast j, hc₀], by rw [hlast, hc₀],
    Fin.lastCases (by rw [hlast, hc₀]) fun j ↦ by rw [hcast j, hc₀]⟩
private lemma signedGridZMod_row_sum_eq_zero {r k T : ℕ} (hT : 1 ≤ T) (sgn : Fin r → Bool)
    {θ : Fin r → Fin k → ℝ} (hθ : ∀ a, θ a ∈ fGrid T k) (a : Fin r) :
    ∑ e ∈ (univ : Finset (GridCell r k)).filter (·.1 = a), signedGridZMod T sgn θ e = 0 := by
  obtain ⟨_, _, hc, hl, _⟩ := zeroSumAugment_mem_fGrid_eq hT (hθ a)
  rw [Finset.sum_filter, Fintype.sum_prod_type_right]; simp only [Finset.sum_ite_eq', mem_univ,
    ↓reduceIte, Fin.sum_univ_castSucc, signedGridZMod_def, hl, hc]
  by_cases hs : sgn a <;> simp [hs, sum_neg_distrib]
private lemma signedGridZMod_block_sum_eq_zero {r k T : ℕ} (hT : 1 ≤ T) (sgn : Fin r → Bool)
    {θ : Fin r → Fin k → ℝ} (hθ : ∀ a, θ a ∈ fGrid T k) {B : Finset (GridCell r k)}
    (hres : ∃ m : ℤ, ∑ e ∈ B, signedFreq sgn θ e = 2 * Real.pi * (m : ℝ)) :
    ∑ e ∈ B, signedGridZMod T sgn θ e = 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haug a j := (zeroSumAugment_mem_fGrid_eq hT (hθ a)).choose_spec.2.2.2 j
  let m (e : GridCell r k) : ℤ := (if sgn e.1 then -1 else 1) *
    ⌊zeroSumAugment (θ e.1) e.2 * (T : ℝ) / (2 * Real.pi)⌋
  have hm_f (e : GridCell r k) : signedFreq sgn θ e = 2 * Real.pi * (m e : ℝ) / T := by
    rw [signedFreq_def, haug e.1 e.2]; dsimp only [m]; split_ifs <;> push_cast <;> ring
  obtain ⟨q, hq⟩ := hres; have hq_int : ∑ e ∈ B, m e = (T : ℤ) * q := by
    apply Int.cast_injective (α := ℝ); simp_rw [hm_f, ← sum_div, ← mul_sum] at hq
    rw [div_eq_iff hT_ne] at hq; push_cast; exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  simp_rw [show ∀ e, signedGridZMod T sgn θ e = (m e : ZMod T) from fun e ↦ by
    simp only [m, signedGridZMod_def, Int.cast_mul]; split_ifs <;> simp,
    ← Int.cast_sum, hq_int, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
private lemma injOn_signedGridZMod {r k T : ℕ} [NeZero T] (hT : 1 ≤ T) (sgn : Fin r → Bool) :
    Set.InjOn (signedGridZMod T sgn) {θ : Fin r → Fin k → ℝ | ∀ a, θ a ∈ fGrid T k} := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  choose ℓ₁ hℓ₁ hc₁ _ _ using fun a : Fin r ↦ zeroSumAugment_mem_fGrid_eq hT (hθ₁ a)
  choose ℓ₂ hℓ₂ hc₂ _ _ using fun a : Fin r ↦ zeroSumAugment_mem_fGrid_eq hT (hθ₂ a)
  ext a j; have hc := congrFun hEq (a, j.castSucc); simp only [signedGridZMod_def, hc₁, hc₂] at hc
  have hzm : ((ℓ₁ a j).1 : ZMod T) = ((ℓ₂ a j).1 : ZMod T) := by cases hs : sgn a <;>
    simpa only [hs, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul, neg_inj] using hc
  rw [← fourierGridIdxEquivZMod_apply, ← fourierGridIdxEquivZMod_apply] at hzm
  rw [hℓ₁ a j, hℓ₂ a j, fourierGridIdxEquivZMod.injective hzm]
private lemma card_resonant_frontier_le {r k T : ℕ} [NeZero T] (hT : 1 ≤ T) (sgn : Fin r → Bool)
    {ν : GridPart r k} (E_fix : Finset (GridCell r k))
    (hconn : (incidenceGraph ν (univ \ E_fix)).Connected) (C₀ : Finset (Fin r ⊕ ν.parts))
    (hC₀ : C₀.Nonempty) (Sol : Finset (Fin r → Fin k → ℝ))
    (hSol_sub : Sol ⊆ Fintype.piFinset fun _ ↦ fGrid T k) (hfix : ∀ θ₁ ∈ Sol, ∀ θ₂ ∈ Sol,
      ∀ e ∈ E_fix, signedGridZMod T sgn θ₁ e = signedGridZMod T sgn θ₂ e) (hblk : ∀ θ ∈ Sol,
      ∀ B : ν.parts, Sum.inr B ∉ C₀ → ∃ m : ℤ, ∑ e ∈ B.1, signedFreq sgn θ e = 2 * Real.pi * m) :
    Sol.card ≤ T ^ (r * (k + 1) - (r + ν.parts.card - C₀.card + E_fix.card)) ∧
      r + ν.parts.card - C₀.card + E_fix.card ≤ r * (k + 1) := by
  obtain ⟨L, hL, hlen⟩ := exists_peelList_of_connected hconn C₀ hC₀
  obtain ⟨hnd, hsub, _⟩ := peelList_nodup_and_subset hL
  let T₀ := (L.map Prod.snd).toFinset; let E_free := (univ : Finset (GridCell r k)) \ (T₀ ∪ E_fix)
  have hbad : (T₀ ∪ E_fix).card = r + ν.parts.card - C₀.card + E_fix.card := by
    rw [card_union_of_disjoint (disjoint_right.mpr fun _ he hT₀ ↦ (Finset.mem_sdiff.mp
      (hsub hT₀)).2 he), List.toFinset_card_of_nodup hnd, List.length_map, hlen, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_coe]
  have hE : E_free.card = r * (k + 1) - (r + ν.parts.card - C₀.card + E_fix.card) := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hbad]
  refine ⟨hE ▸ (card_image_of_injOn (f := fun θ (e : E_free) ↦ signedGridZMod T sgn θ e.1)
    fun θ₁ h₁ θ₂ h₂ hfeq ↦ ?_).symm.trans_le ((card_le_univ _).trans_eq (by simp [ZMod.card])),
    hbad ▸ (card_le_univ (T₀ ∪ E_fix)).trans_eq (by simp)⟩
  have hg₁ a := Fintype.mem_piFinset.mp (hSol_sub h₁) a
  have hg₂ a := Fintype.mem_piFinset.mp (hSol_sub h₂) a
  exact injOn_signedGridZMod hT sgn hg₁ hg₂ (funext fun e ↦ sub_eq_zero.mp <|
    zmod_eq_zero_of_isPeelList (fun e ↦ signedGridZMod T sgn θ₁ e - signedGridZMod T sgn θ₂ e) hL
      (fun
        | Sum.inl a, _ => by simp only [incidentEdges_inl, sum_sub_distrib, sub_eq_zero,
            signedGridZMod_row_sum_eq_zero hT sgn hg₁ a,
            signedGridZMod_row_sum_eq_zero hT sgn hg₂ a]
        | Sum.inr B, hv => by simp only [incidentEdges_inr, sum_sub_distrib, sub_self,
            signedGridZMod_block_sum_eq_zero hT sgn hg₁ (hblk θ₁ h₁ B hv),
            signedGridZMod_block_sum_eq_zero hT sgn hg₂ (hblk θ₂ h₂ B hv)])
      (fun e he ↦ sub_eq_zero.mpr <| if hx : e ∈ E_fix then hfix θ₁ h₁ θ₂ h₂ e hx else congrFun
        hfeq ⟨e, Finset.mem_sdiff.mpr ⟨mem_univ e, fun hb ↦ (mem_union.mp hb).elim he hx⟩⟩) e)

/-- Unified counting bound for resonant frequency tuples: when `S ≠ univ`,
`|Sol| * T^|S| ≤ T^{r * k}`. -/
theorem card_resonantGrid_mul_pow_le_of_ne_univ {r k T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (sgn : Fin r → Bool) {ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))}
    (hind : IsIndecomposablePartition (rectRowFinpartition r (k + 1) (Nat.succ_pos k)) ν)
    {S : Finset ν.parts} (hSne : S ≠ univ) (Sol : Finset (Fin r → Fin k → ℝ)) (hSol_sub : Sol ⊆
      Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)
    (hSol_res : ∀ θ ∈ Sol, ∀ B ∈ S, ∃ m : ℤ, ∑ e ∈ B.1, signedFreq sgn θ e = 2 * Real.pi * m) :
    Sol.card * T ^ S.card ≤ T ^ (r * k) := by
  have : NeZero T := ⟨by omega⟩; let C₀ : Finset (Fin r ⊕ ν.parts) := (univ \ S).image Sum.inr
  obtain ⟨hcard, hle⟩ := card_resonant_frontier_le hT sgn ∅
    (by simpa using connected_incidenceGraph_univ (by omega) hind) C₀
    ((sdiff_nonempty.mpr (Finset.ssubset_univ_iff.mpr hSne).not_subset).image Sum.inr) Sol hSol_sub
    (fun _ _ _ _ _ h ↦ absurd h (notMem_empty _)) fun θ hθ B hv ↦ hSol_res θ hθ B
      (by_contra fun hn ↦ hv (mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
  have hC₀ : C₀.card = ν.parts.card - S.card := by
    rw [card_image_of_injective _ Sum.inr_injective, card_sdiff, inter_eq_left.mpr (subset_univ _),
      card_univ, Fintype.card_coe]
  rw [hC₀, card_empty] at hcard hle
  have := (card_le_univ S).trans_eq (Fintype.card_coe ν.parts); rw [Nat.mul_succ] at hle
  exact (Nat.mul_le_mul_right _ hcard).trans_eq (by
    rw [← pow_add]; congr 1; rw [Nat.mul_succ]; omega)

/-- Unified counting bound for resonant frequency tuples: `|Sol(ν, S)| * T^|S| ≤ T^{r * k + 1}`. -/
theorem card_resonantGrid_mul_pow_le {r k T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T) (sgn : Fin r → Bool)
    {ν : Finpartition (univ : Finset (Fin r × Fin (k + 1)))}
    (hind : IsIndecomposablePartition (rectRowFinpartition r (k + 1) (Nat.succ_pos k)) ν)
    (S : Finset ν.parts) (Sol : Finset (Fin r → Fin k → ℝ)) (hSol_sub : Sol ⊆
      Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)
    (hSol_res : ∀ θ ∈ Sol, ∀ B ∈ S, ∃ m : ℤ, ∑ e ∈ B.1, signedFreq sgn θ e = 2 * Real.pi * m) :
    Sol.card * T ^ S.card ≤ T ^ (r * k + 1) := by
  by_cases hSu : S = univ
  · subst hSu; have : NeZero T := ⟨by omega⟩
    obtain ⟨hcard, hle⟩ := card_resonant_frontier_le hT sgn ∅
      (by simpa using connected_incidenceGraph_univ (by omega) hind) {Sum.inl ⟨0, hr⟩}
      (singleton_nonempty _) Sol hSol_sub (fun _ _ _ _ _ h ↦ absurd h (notMem_empty _))
      fun θ hθ B _ ↦ hSol_res θ hθ B (mem_univ B)
    rw [card_singleton, card_empty] at hcard hle; rw [Nat.mul_succ] at hle
    have := one_le_card.mpr (ν.parts_nonempty (nonempty_iff_ne_empty.mp ⟨(⟨0, hr⟩, 0), mem_univ _⟩))
    exact (by simpa using Nat.mul_le_mul_right (T ^ ν.parts.card) hcard : Sol.card * T ^
      (univ : Finset ν.parts).card ≤ _).trans_eq (by
        rw [← pow_add]; congr 1; rw [Nat.mul_succ]; omega)
  · exact (card_resonantGrid_mul_pow_le_of_ne_univ hr hT sgn hind hSu Sol hSol_sub hSol_res).trans
      (Nat.pow_le_pow_right hT (Nat.le_succ _))
private lemma forall_row_mem_of_nonResonant {k : ℕ} (sgn : Fin 2 → Bool) {ν : GridPart 2 k}
    (hind : IsIndecomposablePartition (rectRowFinpartition 2 (k + 1) (Nat.succ_pos k)) ν)
    {θ : Fin 2 → Fin k → ℝ} (hnr : ∀ a : Fin 2, isNonResonantFreq (θ a))
    (hres : ∀ B ∈ ν.parts, ∃ m : ℤ, ∑ e ∈ B, signedFreq sgn θ e = 2 * Real.pi * (m : ℝ)) :
    ∀ B ∈ ν.parts, (∃ e ∈ B, e.1 = 0) ∧ (∃ e ∈ B, e.1 = 1) := by
  rw [isIndecomposablePartition_iff] at hind
  have hother (a : Fin 2) : ∀ B ∈ ν.parts, ∃ e ∈ B, e.1 ≠ a := fun B hB ↦ by
    by_contra! hall; let J := B.image Prod.snd
    have hJ_nu : J ≠ univ := fun hJu ↦ by
      let Ra : Finset (GridCell 2 k) := univ.map ⟨(a, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hBR : B = Ra := Subset.antisymm (fun e he ↦ Finset.mem_map.mpr ⟨e.2, mem_univ _,
        Prod.ext (hall e he).symm rfl⟩) fun e he ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
          obtain ⟨e', he'B, he'2⟩ := mem_image.mp (hJu ▸ mem_univ j); change (a, j) ∈ B
          exact (Prod.ext (hall e' he'B) he'2 : e' = (a, j)) ▸ he'B
      have hne : {Ra} ≠ (rectRow 2 k).parts := fun hEq ↦ by
        have hb : univ.map ⟨(1 - a, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩ ∈ ({Ra} : Finset _) :=
          hEq ▸ rectRowFinpartition_parts 2 (k + 1) (Nat.succ_pos k) ▸
            mem_image_of_mem _ (mem_univ _)
        obtain ⟨_, _, hj⟩ := Finset.mem_map.mp
          (mem_singleton.mp hb ▸ Finset.mem_map.mpr ⟨0, mem_univ _, rfl⟩)
        exact absurd (Prod.mk.inj hj).1 (by fin_cases a <;> decide)
      obtain ⟨B', hB', ⟨x, hx⟩, ⟨y, hy⟩⟩ := hind {Ra} (Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr (rectRowFinpartition_parts 2 (k + 1) (Nat.succ_pos k) ▸
          mem_image_of_mem _ (mem_univ a)), hne⟩) (singleton_nonempty Ra)
      simp only [sup_singleton, id_eq, ← hBR, mem_inter, Finset.mem_sdiff] at hx hy
      exact hy.2 (ν.eq_of_mem_parts hB' hB hx.1 hx.2 ▸ hy.1)
    obtain ⟨m, hm⟩ := hres B hB; rw [show ∑ e ∈ B, signedFreq sgn θ e = (if sgn a then -1 else 1) *
        ∑ j ∈ J, zeroSumAugment (θ a) j from by
      rw [mul_sum, Finset.sum_image fun e₁ h₁ e₂ h₂ hj ↦ Prod.ext ((hall e₁ h₁).trans
        (hall e₂ h₂).symm) hj]; exact sum_congr rfl fun e he ↦ by simp [signedFreq_def, hall e he]]
      at hm
    refine (isNonResonantFreq_iff_forall_proper_zeroSumAugment (θ a)).mp (hnr a) J
      ((ν.nonempty_of_mem_parts hB).image Prod.snd) hJ_nu ?_
    cases hs : sgn a <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hm
    exacts [⟨m, by linarith⟩, ⟨-m, by push_cast; linarith⟩]
  intro B hB; obtain ⟨e₀, he₀, _⟩ := hother 1 B hB; obtain ⟨e₁, he₁, _⟩ := hother 0 B hB
  exact ⟨⟨e₀, he₀, by have := e₀.1.isLt; omega⟩, ⟨e₁, he₁, by have := e₁.1.isLt; omega⟩⟩

/-- Boundary `r = 2` counting bound: on `G_bnd × G_bnd` with `S = univ`, fixing one boundary
coordinate `θ₀ j₀ = π` removes one degree of freedom and yields `|Sol| * T^p ≤ k * T^{2k}`. -/
theorem card_resonantGrid_boundary_mul_pow_le {k T : ℕ} (hT : 1 ≤ T) (sgn : Fin 2 → Bool)
    {ν : Finpartition (univ : Finset (Fin 2 × Fin (k + 1)))}
    (hind : IsIndecomposablePartition (rectRowFinpartition 2 (k + 1) (Nat.succ_pos k)) ν)
    (Sol : Finset (Fin 2 → Fin k → ℝ)) (hSol_sub : Sol ⊆ Fintype.piFinset fun _ : Fin 2 ↦
      (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T).filter fun θ ↦ ∃ j, θ j = Real.pi)
    (hSol_nr : ∀ θ ∈ Sol, ∀ a : Fin 2, isNonResonantFreq (θ a)) (hSol_res :
      ∀ θ ∈ Sol, ∀ B ∈ ν.parts, ∃ m : ℤ, ∑ e ∈ B, signedFreq sgn θ e = 2 * Real.pi * m) :
    Sol.card * T ^ ν.parts.card ≤ k * T ^ (2 * k) := by
  have : NeZero T := ⟨by omega⟩; by_cases hSol_ne : Sol.Nonempty
  · obtain ⟨θ₀, hθ₀⟩ := hSol_ne
    have hmix := forall_row_mem_of_nonResonant sgn hind (hSol_nr θ₀ hθ₀) (hSol_res θ₀ hθ₀)
    have hslice (j₀ : Fin k) : (Sol.filter fun θ ↦ θ 0 j₀ = Real.pi).card * T ^ ν.parts.card ≤
        T ^ (2 * k) := by
      obtain ⟨hcard, hle⟩ := card_resonant_frontier_le hT sgn {(0, j₀.castSucc)}
        (by rw [sdiff_singleton_eq_erase]; exact connected_incidenceGraph_erase j₀ hmix)
        {Sum.inl 0} (singleton_nonempty _) (Sol.filter fun θ ↦ θ 0 j₀ = Real.pi)
        ((filter_subset _ _).trans fun θ hθ ↦ Fintype.mem_piFinset.mpr fun a ↦
          (mem_filter.mp (Fintype.mem_piFinset.mp (hSol_sub hθ) a)).1)
        (fun θ₁ h₁ θ₂ h₂ e he ↦ by obtain rfl := mem_singleton.mp he; simp only [signedGridZMod_def,
          zeroSumAugment_castSucc, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2])
        (fun θ hθ B _ ↦ hSol_res θ (mem_filter.mp hθ).1 B.1 B.2)
      rw [card_singleton, card_singleton] at hcard hle
      have := one_le_card.mpr (ν.parts_nonempty (nonempty_iff_ne_empty.mp ⟨(0, 0), mem_univ _⟩))
      exact (Nat.mul_le_mul_right _ hcard).trans_eq (by rw [← pow_add]; congr 1; omega)
    exact ((Nat.mul_le_mul_right _ ((card_le_card fun θ hθ ↦ let ⟨j₀, hj₀⟩ :=
      (mem_filter.mp (Fintype.mem_piFinset.mp (hSol_sub hθ) 0)).2; mem_biUnion.mpr ⟨j₀, mem_univ j₀,
        mem_filter.mpr ⟨hθ, hj₀⟩⟩).trans card_biUnion_le)).trans_eq (sum_mul _ _ _)).trans
      ((sum_le_sum fun j₀ _ ↦ hslice j₀).trans_eq (by simp))
  · rw [not_nonempty_iff_eq_empty.mp hSol_ne, card_empty, zero_mul]; exact Nat.zero_le _
end IncidenceRank

/-! ### 2. `O(T^{-(r-1)})` Joint Cumulant Decay and Real Order-`r` Vanishing -/
section CumulantDecayBounds
private abbrev indecGE2 (r k : ℕ) : Finset (GridPart r k) :=
  univ.filter fun ν ↦ IsIndecomposablePartition (rectRow r k) ν ∧ ∀ B ∈ ν.parts, 2 ≤ B.card
private lemma mem_torusBox_of_mem_fGrid {k T : ℕ} (hT : 1 ≤ T) {θ : Fin k → ℝ}
    (hθ : θ ∈ fGrid T k) :
    θ ∈ torusBox k := torusBox_def k ▸ fun j _ ↦
  Set.Ioc_subset_Icc_self ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ j)).1

/-- Uniform sup-norm `sup_{θ ∈ [-π, π]^k} ‖g(θ)‖` of `g : (Fin k → ℝ) → ℂ`. -/
noncomputable def torusNormSup {k : ℕ} (g : (Fin k → ℝ) → ℂ) : ℝ :=
  sSup ((fun θ ↦ ‖g θ‖) '' torusBox k)
theorem torusNormSup_def {k : ℕ} (g : (Fin k → ℝ) → ℂ) :
    torusNormSup g = sSup ((fun θ ↦ ‖g θ‖) '' torusBox k) := rfl
theorem torusNormSup_nonneg {k : ℕ} (g : (Fin k → ℝ) → ℂ) : 0 ≤ torusNormSup g :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
theorem norm_le_torusNormSup {k : ℕ} {g : (Fin k → ℝ) → ℂ} (hg : IsBoundedOnTorus g)
    {θ : Fin k → ℝ} (hθ : θ ∈ torusBox k) : ‖g θ‖ ≤ torusNormSup g := by
  rw [torusNormSup_def]; obtain ⟨B, hB⟩ := (isBoundedOnTorus_def g).mp hg
  exact le_csSup ⟨B, fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hB x hx⟩ ⟨θ, hθ, rfl⟩

/-- Per-block cumulant bound constant `C_{m-1, 0}(X) + 2 C_{m-1, 1}(X)` for block size `m`. -/
noncomputable def blockCumulantNorm {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (X : ℤ → Ω → ℝ)
    (P : Measure Ω) : ℝ := cumulantZeroNorm (m - 1) X P + 2 * cumulantFirstMomentNorm (m - 1) X P
theorem blockCumulantNorm_def {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (X : ℤ → Ω → ℝ)
    (P : Measure Ω) : blockCumulantNorm m X P =
      cumulantZeroNorm (m - 1) X P + 2 * cumulantFirstMomentNorm (m - 1) X P := rfl
theorem blockCumulantNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (X : ℤ → Ω → ℝ)
    (P : Measure Ω) : 0 ≤ blockCumulantNorm m X P :=
  add_nonneg (cumulantZeroNorm_nonneg _ X P)
    (mul_nonneg zero_le_two (cumulantFirstMomentNorm_nonneg _ X P))

/-- Uniform `O(T^{-(r-1)})` cumulant constant for `r`th-order products of `polyspectralMeanEst`. -/
noncomputable def polyspectralCumulantBound {Ω : Type*} [MeasurableSpace Ω] (r k : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : Fin r → (Fin k → ℝ) → ℂ) : ℝ :=
  (2 * Real.pi) ^ (r * k) * (∏ a : Fin r, torusNormSup (g a)) *
    ∑ ν ∈ ((univ : Finset (Finpartition (univ : Finset (Fin r × Fin (k + 1))))).filter
      (fun ν ↦ IsIndecomposablePartition (rectRowFinpartition r (k + 1) (Nat.succ_pos k)) ν ∧
        ∀ B ∈ ν.parts, 2 ≤ B.card)),
      (2 : ℝ) ^ ν.parts.card * ∏ B ∈ ν.parts, blockCumulantNorm B.card X P
theorem polyspectralCumulantBound_def {Ω : Type*} [MeasurableSpace Ω] (r k : ℕ) (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (g : Fin r → (Fin k → ℝ) → ℂ) : polyspectralCumulantBound r k X P g =
      (2 * Real.pi) ^ (r * k) * (∏ a : Fin r, torusNormSup (g a)) *
      ∑ ν ∈ ((univ : Finset (Finpartition (univ : Finset (Fin r × Fin (k + 1))))).filter
        (fun ν ↦ IsIndecomposablePartition (rectRowFinpartition r (k + 1) (Nat.succ_pos k)) ν ∧
          ∀ B ∈ ν.parts, 2 ≤ B.card)),
        (2 : ℝ) ^ ν.parts.card * ∏ B ∈ ν.parts, blockCumulantNorm B.card X P := rfl
theorem polyspectralCumulantBound_nonneg {Ω : Type*} [MeasurableSpace Ω] (r k : ℕ)
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (g : Fin r → (Fin k → ℝ) → ℂ) :
    0 ≤ polyspectralCumulantBound r k X P g := polyspectralCumulantBound_def r k X P g ▸
  mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun a _ ↦ torusNormSup_nonneg (g a)))
    (sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
      (prod_nonneg fun B _ ↦ blockCumulantNorm_nonneg B.card X P))
private noncomputable def sliceMeanEst {k : ℕ} {Ω : Type*} (F : Finset (Fin k → ℝ)) (T : ℕ)
    (X : ℤ → Ω → ℝ) (g : (Fin k → ℝ) → ℂ) (ω : Ω) : ℂ := ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
  ∑ θ ∈ F, higherPeriodogram T k X θ ω * g θ * (nonResonantIndicator θ : ℂ)
private lemma sliceMeanEst_signed_eq {k T : ℕ} {Ω : Type*} (F : Finset (Fin k → ℝ))
    (X : ℤ → Ω → ℝ) (g : (Fin k → ℝ) → ℂ) (b : Bool) (ω : Ω) :
    (if b then conj (sliceMeanEst F T X g ω) else sliceMeanEst F T X g ω) =
      ((2 * Real.pi : ℂ) ^ k / (T : ℂ) ^ (k + 1)) * ∑ θ ∈ F, ((if b then conj (g θ) else g θ) *
        (nonResonantIndicator θ : ℂ)) * ∏ j : Fin (k + 1),
          sampleDFT T X (if b then -zeroSumAugment θ j else zeroSumAugment θ j) ω := by
  rcases eq_or_ne T 0 with rfl | _; · cases b <;> simp [sliceMeanEst, higherPeriodogram_def]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, sliceMeanEst, higherPeriodogram_def,
    map_mul, map_div₀, map_pow, Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    map_sum, map_inv₀, map_prod, conj_sampleDFT, conj_ofReal, ofReal_natCast, div_pow, pow_succ,
    mul_sum] <;> exact sum_congr rfl fun _ _ ↦ by ring
private lemma norm_complexJointCumulant_block_le {r k T : ℕ} (hT : 1 ≤ T) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (r * (k + 1)) X P)
    (hh : ∀ m, 2 ≤ m → m ≤ r * (k + 1) → HasAssumptionA m X P) (sgn : Fin r → Bool)
    {θ : Fin r → Fin k → ℝ} (hθ : ∀ a, θ a ∈ fGrid T k) {B : Finset (GridCell r k)}
    (hB2 : 2 ≤ B.card) (p : Prop) [Decidable p]
    (hp : p ↔ ∃ m : ℤ, ∑ e ∈ B, signedFreq sgn θ e = 2 * Real.pi * (m : ℝ)) :
    ‖complexJointCumulant B (fun e ↦ sampleDFT T X (signedFreq sgn θ e)) P‖ ≤
      (if p then (T : ℝ) else 1) * blockCumulantNorm B.card X P := by
  have hBle : B.card ≤ r * (k + 1) := (card_le_univ B).trans_eq (by simp)
  have hhB := (hasAssumptionA_def B.card X P).mp (hh B.card hB2 hBle)
  rw [blockCumulantNorm_def]; by_cases hp' : p
  · simp only [eq_true hp', ite_true]; let ξ₀ : Fin (B.card - 1) → ℝ := fun i ↦
      signedFreq sgn θ (B.equivFin.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le _ _)⟩).1
    have ha := norm_add_le ((T : ℂ) * polyspectralDensity X P ξ₀) (complexJointCumulant B (fun e ↦
      sampleDFT T X (signedFreq sgn θ e)) P - (T : ℂ) * polyspectralDensity X P ξ₀)
    have hT_le : ‖(T : ℂ) * polyspectralDensity X P ξ₀‖ ≤
        (T : ℝ) * cumulantZeroNorm (B.card - 1) X P := by
      rw [norm_mul, Complex.norm_natCast]; exact mul_le_mul_of_nonneg_left
        (norm_polyspectralDensity_le (summable_abs_autocumulant_of_hasCumulantFirstMoment hhB) ξ₀)
        (Nat.cast_nonneg T)
    rw [add_sub_cancel] at ha; linarith [ha, hT_le,
      norm_complexJointCumulant_finset_sampleDFT_resonant_le (card_pos.mp (by omega))
        (hX.mono hBle) hhB T (hp.mp hp'), le_mul_of_one_le_left (mul_nonneg zero_le_two
        (cumulantFirstMomentNorm_nonneg (B.card - 1) X P)) (by exact_mod_cast hT : (1 : ℝ) ≤ T)]
  · simp only [eq_false hp', ite_false]; have hgrid : ∀ e ∈ B, ∃ ℓ : ℤ, signedFreq sgn θ e =
        angularFourierFreq T ℓ := fun e _ ↦ by
      obtain ⟨_, _, _, _, haug⟩ := zeroSumAugment_mem_fGrid_eq hT (hθ e.1)
      let q := ⌊zeroSumAugment (θ e.1) e.2 * T / (2 * Real.pi)⌋
      rw [signedFreq_def, (haug e.2).trans (angularFourierFreq_def T q).symm]
      by_cases hs : sgn e.1; exacts [⟨-q, by simp [hs, angularFourierFreq_neg]⟩, ⟨q, by simp [hs]⟩]
    rw [one_mul]; linarith [cumulantZeroNorm_nonneg (B.card - 1) X P,
      norm_complexJointCumulant_finset_sampleDFT_nonresonant_grid_le hT (card_pos.mp (by omega))
        (hX.mono hBle) hhB hgrid (mt hp.mpr hp')]
private lemma norm_complexJointCumulant_sliceMeanEst_le {r k T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (r * (k + 1)) X P)
    (hh : ∀ m, 2 ≤ m → m ≤ r * (k + 1) → HasAssumptionA m X P) (sgn : Fin r → Bool)
    (g : Fin r → (Fin k → ℝ) → ℂ) (hg : ∀ a, IsBoundedOnTorus (g a))
    (F : Fin r → Finset (Fin k → ℝ)) (hF_sub : ∀ a, F a ⊆ fGrid T k) {E_bound : ℝ}
    (hcount : ∀ ν ∈ indecGE2 r k, ∀ S : Finset ν.parts, ∀ Sol ⊆ Fintype.piFinset F,
      (∀ θ ∈ Sol, (∀ a : Fin r, isNonResonantFreq (θ a)) ∧ ∀ B ∈ S, ∃ m : ℤ,
        ∑ e ∈ B.1, signedFreq sgn θ e = 2 * Real.pi * (m : ℝ)) →
      (Sol.card : ℝ) * (T : ℝ) ^ S.card ≤ E_bound) :
    ‖complexJointCumulant univ (fun a ω ↦ if sgn a then conj (sliceMeanEst (F a) T X (g a) ω)
      else sliceMeanEst (F a) T X (g a) ω) P‖ ≤
      polyspectralCumulantBound r k X P g * E_bound / (T : ℝ) ^ (r * (k + 1)) := by
  classical
  let c₀ : ℂ := (2 * Real.pi : ℂ) ^ k / (T : ℂ) ^ (k + 1)
  let c (a : Fin r) (θ : Fin k → ℝ) :=
    (if sgn a then conj (g a θ) else g a θ) * (nonResonantIndicator θ : ℂ)
  let W (a : Fin r) (θ : Fin k → ℝ) (ω : Ω) := ∏ j : Fin (k + 1),
    sampleDFT T X (if sgn a then -zeroSumAugment θ j else zeroSumAugment θ j) ω
  let kBlk (θ : Fin r → Fin k → ℝ) (B : Finset (GridCell r k)) :=
    complexJointCumulant B (fun e ↦ sampleDFT T X (signedFreq sgn θ e)) P
  have hW_mem a θ (_ : θ ∈ F a) : MemLp (W a θ) (Fintype.card (Fin r) : ℝ≥0∞) P := by
    rw [Fintype.card_fin, ← inv_inv (r : ℝ≥0∞), show ((r : ℝ≥0∞))⁻¹ = ∑ _j : Fin (k + 1),
      (((r * (k + 1) : ℕ) : ℝ≥0∞))⁻¹ by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr (by omega)))
        (.inl (ENNReal.natCast_ne_top _)), mul_comm, mul_assoc, ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr k.succ_ne_zero) (ENNReal.natCast_ne_top _), mul_one]]
    exact MemLp.fun_prod fun _ _ ↦ memLp_sampleDFT (fun t ↦ hX.memLp t) T _
  simp_rw [show ∀ a ω, (if sgn a then conj (sliceMeanEst (F a) T X (g a) ω) else sliceMeanEst
      (F a) T X (g a) ω) = ∑ θ ∈ F a, (c₀ * c a θ) * W a θ ω from fun a ω ↦ by
      rw [sliceMeanEst_signed_eq, mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm,
    complexJointCumulant_finsetSum_of_memLp F (fun a θ ↦ c₀ * c a θ) W hW_mem, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, mul_assoc, ← mul_sum, norm_mul, norm_pow]
  have hc₀ : ‖c₀‖ ^ r = (2 * Real.pi) ^ (r * k) / (T : ℝ) ^ (r * (k + 1)) := by
    simp only [c₀, norm_div, norm_pow, Complex.norm_natCast, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_pow, ← pow_mul,
      mul_comm k r, mul_comm (k + 1) r]
  let gSup := ∏ a : Fin r, torusNormSup (g a)
  have hgSup : 0 ≤ gSup := prod_nonneg fun a _ ↦ torusNormSup_nonneg (g a)
  suffices hmain : ‖∑ θ ∈ Fintype.piFinset F, (∏ a : Fin r, c a (θ a)) * complexJointCumulant univ
      (fun a ω ↦ W a (θ a) ω) P‖ ≤ gSup * (∑ ν ∈ indecGE2 r k, (2 : ℝ) ^ ν.parts.card *
      ∏ B ∈ ν.parts, blockCumulantNorm B.card X P) * E_bound by
    rw [hc₀, polyspectralCumulantBound_def]
    exact (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq (by ring)
  have hinner (θ : Fin r → Fin k → ℝ) : complexJointCumulant univ (fun a ω ↦ W a (θ a) ω) P =
      ∑ ν ∈ univ.filter (IsIndecomposablePartition (rectRow r k)), ∏ B ∈ ν.parts, kBlk θ B :=
    (complexJointCumulant_congr fun a _ ω ↦ prod_congr rfl fun j _ ↦ by
      simp only [signedFreq_def]; split_ifs <;> simp).trans
      (complexJointCumulant_prod_fin_eq_sum_indecomposable (Nat.pos_of_ne_zero (by omega))
        (Nat.succ_pos k) _ P)
  simp_rw [hinner, mul_sum]; rw [sum_comm, ← sum_subset (s₁ := indecGE2 r k)
    (fun ν hν ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hν).2.1⟩) fun ν hν hnot ↦
    sum_eq_zero fun θ _ ↦ by
      obtain ⟨B, hB, _⟩ : ∃ B ∈ ν.parts, ¬ 2 ≤ B.card := by
        by_contra! h; exact hnot (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hν).2, h⟩)
      exact mul_eq_zero_of_right _ (prod_eq_zero hB
        (complexJointCumulant_finset_sampleDFT_eq_zero_of_card_eq_one_of_mean_zero
          (by have := one_le_card.mpr (ν.nonempty_of_mem_parts hB); omega)
          (hX.mono (Nat.mul_pos hr k.succ_pos)) ((isZeroMean_def X P).mp hmean 0) T _))]
  refine (norm_sum_le _ _).trans ?_; rw [sum_mul]; refine sum_le_sum fun ν hν ↦ ?_
  let G_nr := (Fintype.piFinset F).filter fun θ ↦ ∀ a : Fin r, isNonResonantFreq (θ a)
  let resSet (θ : Fin r → Fin k → ℝ) : Finset ν.parts := univ.filter fun B : ν.parts ↦
    ∃ m : ℤ, ∑ e ∈ B.1, signedFreq sgn θ e = 2 * Real.pi * (m : ℝ)
  rw [← sum_subset (s₁ := G_nr) (filter_subset _ _) fun θ hθ hnot ↦ by
      obtain ⟨a, ha⟩ : ∃ a : Fin r, ¬ isNonResonantFreq (θ a) := by
        by_contra! h; exact hnot (mem_filter.mpr ⟨hθ, h⟩)
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ a)
        (by simp [c, nonResonantIndicator_of_neg ha])) _,
    ← sum_fiberwise_of_maps_to (g := resSet) (t := univ) (fun _ _ ↦ mem_univ _)]
  let bProd := ∏ B ∈ ν.parts, blockCumulantNorm B.card X P
  have hbProd : 0 ≤ bProd := prod_nonneg fun B _ ↦ blockCumulantNorm_nonneg B.card X P
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ : Finset ν.parts ↦ gSup * bProd *
    E_bound) fun S _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, Fintype.card_finset,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring))
  let Sol := G_nr.filter (fun θ ↦ resSet θ = S)
  refine ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦ gSup * ((T : ℝ) ^ S.card * bProd))
    fun θ hθ ↦ ?_)).trans ?_
  · obtain ⟨hG, hS⟩ := mem_filter.mp hθ; obtain ⟨hFθ, hnr⟩ := mem_filter.mp hG
    have hθ_grid a := hF_sub a (Fintype.mem_piFinset.mp hFθ a)
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_prod _ _).le.trans <| prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) fun a _ ↦ ?_) ?_ (norm_nonneg _) hgSup)
    · simp only [c, nonResonantIndicator_of_pos (hnr a), ofReal_one, mul_one]
      by_cases hs : sgn a <;> simpa [hs] using norm_le_torusNormSup (hg a)
        (mem_torusBox_of_mem_fGrid hT (hθ_grid a))
    · dsimp only [bProd]; rw [norm_prod, ← prod_coe_sort ν.parts (fun B ↦ ‖kBlk θ B‖),
        ← prod_coe_sort ν.parts (fun B ↦ blockCumulantNorm B.card X P)]
      refine (prod_le_prod₀ (g := fun B : ν.parts ↦ (if B ∈ S then (T : ℝ) else 1) *
          blockCumulantNorm B.1.card X P) (fun _ _ ↦ norm_nonneg _) fun B _ ↦ ?_).trans_eq <| by
        rw [prod_mul_distrib, prod_ite, prod_const, prod_const, one_pow, mul_one,
          filter_mem_eq_inter, univ_inter]
      exact norm_complexJointCumulant_block_le hT hX hh sgn hθ_grid
        ((mem_filter.mp hν).2.2 B.1 B.2) (B ∈ S) (by rw [← hS, mem_filter]; simp)
  · rw [sum_const, nsmul_eq_mul]; refine (show (Sol.card : ℝ) * (gSup * ((T : ℝ) ^ S.card *
      bProd)) = gSup * bProd * ((Sol.card : ℝ) * (T : ℝ) ^ S.card) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hcount ν hν S Sol (fun θ hθ ↦ (mem_filter.mp
        (mem_filter.mp hθ).1).1) fun θ hθ ↦ ?_) (mul_nonneg hgSup hbProd))
    obtain ⟨hG, hS⟩ := mem_filter.mp hθ; obtain ⟨_, hnr⟩ := mem_filter.mp hG
    exact ⟨hnr, fun B hBS ↦ (mem_filter.mp (hS ▸ hBS : B ∈ resSet θ)).2⟩

/-- Order-`r` joint cumulant decay `‖Cum(M̂_±(g₁), ..., M̂_±(gᵣ))‖ ≤ C / T^{r - 1}` for
`1 ≤ r`, `1 ≤ T`, and any conjugation signature `sgn : Fin r → Bool`. -/
theorem norm_complexJointCumulant_polyspectralMeanEst_le {r k T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (r * (k + 1)) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ r * (k + 1) → HasAssumptionA m X P) (sgn : Fin r → Bool)
    (g : Fin r → (Fin k → ℝ) → ℂ) (hg : ∀ a, IsBoundedOnTorus (g a)) :
    ‖complexJointCumulant univ (fun a ω ↦ if sgn a then conj (polyspectralMeanEst T X (g a) ω)
        else polyspectralMeanEst T X (g a) ω) P‖ ≤
      polyspectralCumulantBound r k X P g / (T : ℝ) ^ (r - 1) := by
  have hle := (show (fun (a : Fin r) (ω : Ω) ↦ if sgn a then conj (polyspectralMeanEst T X (g a) ω)
        else polyspectralMeanEst T X (g a) ω) = fun a ω ↦ if sgn a then
        conj (sliceMeanEst (fGrid T k) T X (g a) ω) else sliceMeanEst (fGrid T k) T X (g a) ω from
      funext fun _ ↦ funext fun _ ↦ by simp_rw [polyspectralMeanEst_def]; rfl) ▸
    norm_complexJointCumulant_sliceMeanEst_le (E_bound := (T : ℝ) ^ (r * k + 1)) hr hT hmean hX hh
      sgn g hg (fun _ ↦ fGrid T k) (fun _ ↦ Subset.rfl) fun ν hν S Sol hS hc ↦ by
        exact_mod_cast card_resonantGrid_mul_pow_le hr hT sgn (mem_filter.mp hν).2.1 S Sol hS
          fun θ hθ B hBS ↦ (hc θ hθ).2 B hBS
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  refine hle.trans_eq ?_; rw [show r * (k + 1) = r * k + 1 + (r - 1) by
    rw [mul_add, mul_one]; omega, pow_add]; field_simp [hT_pos.ne']; ring

/-- For every order `r ≥ 3`, the scaled real diagonal cumulant
`κ_r(√T · (Re M̂_g(f_k) - Re M_g(f_k))) → 0` as `T → ∞`. -/
theorem tendsto_diagCumulant_sqrt_mul_re_polyspectralMeanEst_zero {r k : ℕ} (hr : 3 ≤ r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (r * (k + 1)) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ r * (k + 1) → HasAssumptionA m X P) (g : (Fin k → ℝ) → ℂ)
    (hg : IsBoundedOnTorus g) : Tendsto (fun T : ℕ ↦ diagCumulant r
      (fun ω ↦ √(T : ℝ) * ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re)) P)
      atTop (𝓝 0) := by
  let C := polyspectralCumulantBound r k X P (fun _ ↦ g)
  have hbound (T : ℕ) (hT : 1 ≤ T) : ‖diagCumulant r (fun ω ↦
      √(T : ℝ) * ((polyspectralMeanEst T X g ω).re - (polyspectralMean X P g).re)) P‖ ≤
        C * ((√(T : ℝ))⁻¹) ^ (r - 2) := by
    let Mhat := polyspectralMeanEst T X g; let sc : ℂ := (√(T : ℝ) : ℂ) * (2⁻¹ : ℂ)
    let c₀ : ℂ := (-(√(T : ℝ) * (polyspectralMean X P g).re) : ℂ)
    let coef : Fin 3 → ℂ := ![sc, sc, c₀]
    let Z : Fin 3 → Ω → ℂ := ![Mhat, fun ω ↦ conj (Mhat ω), fun _ ↦ 1]
    have hM_mem := memLp_polyspectralMeanEst (by omega : 1 ≤ r) (fun t ↦ hX.memLp t) T g
    have hZ_mem (i : Fin 3) : MemLp (Z i) (Fintype.card (Fin r) : ℝ≥0∞) P := by
      rw [Fintype.card_fin]; fin_cases i
      exacts [hM_mem, (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hM_mem, memLp_const 1]
    have hcum : ((diagCumulant r (fun ω ↦ √(T : ℝ) * ((Mhat ω).re -
        (polyspectralMean X P g).re)) P : ℝ) : ℂ) = complexJointCumulant univ (fun (_ : Fin r) ω ↦
        ∑ i : Fin 3, coef i * Z i ω) P := by
      rw [diagCumulant_def, ← complexJointCumulant_ofReal_eq_jointCumulant]
      refine complexJointCumulant_congr fun _ _ ω ↦ ?_
      rw [Fin.sum_univ_three]
      apply Complex.ext
      · simp [coef, Z, sc, c₀]; ring
      · simp [coef, Z, sc, c₀]
    rw [← Complex.norm_real, hcum, complexJointCumulant_finsetSum_of_memLp (fun _ ↦ univ)
      (fun _ ↦ coef) (fun _ ↦ Z) fun _ i _ ↦ hZ_mem i, Fintype.piFinset_univ]
    rw [← sum_subset (s₁ := Fintype.piFinset fun _ : Fin r ↦ ({0, 1} : Finset (Fin 3)))
      (fun _ _ ↦ mem_univ _) fun s _ hs ↦ by
        obtain ⟨a, ha⟩ : ∃ a : Fin r, s a ∉ ({0, 1} : Finset (Fin 3)) := by
          by_contra! h; exact hs (Fintype.mem_piFinset.mpr h)
        have hsa : s a = 2 := (by decide : ∀ x : Fin 3, x ∉ ({0, 1} : Finset _) → x = 2) (s a) ha
        exact mul_eq_zero_of_right _ (complexJointCumulant_eq_zero_of_const
          (by simpa using (by omega : 2 ≤ r)) (mem_univ a) _ 1
          (ae_of_all _ fun _ ↦ by simp [hsa, Z]))]
    refine ((norm_sum_le _ _).trans (sum_le_sum (g := fun _ ↦ (√(T : ℝ) / 2) ^ r *
      (C / (T : ℝ) ^ (r - 1))) fun s hs ↦ ?_)).trans_eq ?_
    · have h01 a : s a = 0 ∨ s a = 1 := by simpa using Fintype.mem_piFinset.mp hs a
      have hpr : ∏ a : Fin r, coef (s a) = sc ^ r :=
        (prod_congr rfl fun a _ ↦ show coef (s a) = sc by
          rcases h01 a with h | h <;> simp [coef, h]).trans (by simp)
      have hZ : complexJointCumulant univ (fun a ω ↦ Z (s a) ω) P = complexJointCumulant univ
          (fun a ω ↦ if decide (s a = 1) then conj (Mhat ω) else Mhat ω) P :=
        complexJointCumulant_congr fun a _ ω ↦ by rcases h01 a with h | h <;> simp [Z, h]
      rw [hpr, hZ, norm_mul, norm_pow, show ‖sc‖ = √(T : ℝ) / 2 by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          norm_inv, Complex.norm_ofNat, div_eq_mul_inv]]
      exact mul_le_mul_of_nonneg_left (norm_complexJointCumulant_polyspectralMeanEst_le (by omega)
        hT hmean hX hh (fun a ↦ decide (s a = 1)) (fun _ ↦ g) (fun _ ↦ hg)) (by positivity)
    · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      rw [sum_const, Fintype.card_piFinset, prod_const, card_pair (by decide : (0 : Fin 3) ≠ 1),
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow,
        inv_pow, show (T : ℝ) ^ (r - 1) = (√(T : ℝ) ^ 2) ^ (r - 1) by rw [Real.sq_sqrt hT_pos.le],
        ← pow_mul, show 2 * (r - 1) = r + (r - 2) by omega, pow_add]
      field_simp [(Real.sqrt_pos.mpr hT_pos).ne']
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ((eventually_ge_atTop 1).mono hbound) <| by
      simpa [show r - 2 ≠ 0 by omega] using tendsto_const_nhds.mul ((tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).pow (r - 2))
end CumulantDecayBounds

/-! ### 3. `O(T^{-2})` `L²` Decay of `Im(polyspectralMeanEst)` -/
section ImaginaryDecay
/-- For `k = 0` and Hermitian `g`, `polyspectralMeanEst` is purely real for all `T`. -/
theorem polyspectralMeanEst_zero_order_im_eq_zero {T : ℕ} {Ω : Type*} (X : ℤ → Ω → ℝ)
    {g : (Fin 0 → ℝ) → ℂ} (hg : IsHermitianWeight g) (ω : Ω) :
    (polyspectralMeanEst T X g ω).im = 0 := by
  rw [← Complex.conj_eq_iff_im, polyspectralMeanEst_def, pow_zero, map_mul, map_one, map_sum]
  exact congrArg _ (sum_congr rfl fun θ _ ↦ by
    rw [map_mul, map_mul, conj_higherPeriodogram, ← hg.neg_eq_conj, conj_ofReal,
      Subsingleton.elim (-θ) θ])
private noncomputable abbrev bndGrid (T k : ℕ) : Finset (Fin k → ℝ) :=
  (fGrid T k).filter fun θ ↦ ∃ j : Fin k, θ j = Real.pi
private lemma norm_integral_boundaryMeanEst_le {k : ℕ} (hk : 1 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * (k + 1) → HasAssumptionA m X P) (g : (Fin k → ℝ) → ℂ)
    (hg : IsBoundedOnTorus g) (T : ℕ) (hT : 1 ≤ T) :
    ‖∫ ω, sliceMeanEst (bndGrid T k) T X g ω ∂P‖ ≤ (2 * Real.pi) ^ k * (k : ℝ) *
      ((cumulantZeroNorm k X P + periodogramBiasBound k X P) * torusNormSup g) / (T : ℝ) := by
  let B₀ := (cumulantZeroNorm k X P + periodogramBiasBound k X P) * torusNormSup g
  have hB₀ : 0 ≤ B₀ := mul_nonneg (add_nonneg (cumulantZeroNorm_nonneg k X P)
    (periodogramBiasBound_nonneg k X P)) (torusNormSup_nonneg g)
  have hint_p θ : Integrable (higherPeriodogram T k X θ) P := memLp_one_iff_integrable.mp <| by
    simpa using memLp_higherPeriodogram (r := 1) le_rfl
      (fun t ↦ (hX.mono (by omega : 1 * (k + 1) ≤ 2 * (k + 1))).memLp t) T θ
  have hint_eq : ∫ ω, sliceMeanEst (bndGrid T k) T X g ω ∂P = ((2 * Real.pi / (T : ℝ)) ^ k : ℂ) *
      ∑ θ ∈ bndGrid T k, (∫ ω, higherPeriodogram T k X θ ω ∂P) * g θ *
        (nonResonantIndicator θ : ℂ) := by
    dsimp [sliceMeanEst]; rw [integral_const_mul, integral_finsetSum _ fun θ _ ↦
      ((hint_p θ).mul_const _).mul_const _]; simp_rw [integral_mul_const]
  have hslice (j₀ : Fin k) : ((fGrid T k).filter fun θ ↦ θ j₀ = Real.pi).card ≤ T ^ (k - 1) :=
    (card_image_of_injOn (f := fun (θ : Fin k → ℝ) (j : {j : Fin k // j ≠ j₀}) ↦ θ j.1)
      fun θ₁ h₁ θ₂ h₂ hf ↦ funext fun j ↦ if hj : j = j₀ then hj ▸ (mem_filter.mp h₁).2.trans
        (mem_filter.mp h₂).2.symm else congrFun hf ⟨j, hj⟩).symm.trans_le ((card_le_card
      (image_subset_iff.mpr fun θ hθ ↦ Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp
        (mem_filter.mp hθ).1 j.1)).trans_eq (by simp [Fintype.card_piFinset]))
  have hcard_bnd : (bndGrid T k).card ≤ k * T ^ (k - 1) := ((card_le_card fun θ hθ ↦
    let ⟨j₀, hj₀⟩ := (mem_filter.mp hθ).2; mem_biUnion.mpr ⟨j₀, mem_univ j₀, mem_filter.mpr
      ⟨(mem_filter.mp hθ).1, hj₀⟩⟩).trans card_biUnion_le).trans
    ((sum_le_sum fun j₀ _ ↦ hslice j₀).trans_eq (by simp))
  have hterm (θ : Fin k → ℝ) (hθ : θ ∈ bndGrid T k) :
      ‖(∫ ω, higherPeriodogram T k X θ ω ∂P) * g θ * (nonResonantIndicator θ : ℂ)‖ ≤ B₀ := by
    by_cases hnr : isNonResonantFreq θ
    · have hh1 m (_ : 1 ≤ m) (hmk : m ≤ k) := (hasAssumptionA_succ_iff m X P).mp
        (hh (m + 1) (by omega) (by omega))
      have ha := norm_add_le (polyspectralDensity X P θ)
        ((∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ)
      rw [add_sub_cancel] at ha; rw [nonResonantIndicator_of_pos hnr, ofReal_one, mul_one, norm_mul]
      exact mul_le_mul (ha.trans (add_le_add (norm_polyspectralDensity_le
        (summable_abs_autocumulant_of_hasCumulantFirstMoment (hh1 k hk le_rfl)) θ)
        ((norm_integral_higherPeriodogram_sub_le hk hT (hX.mono (by omega)) hh1 (mem_filter.mp hθ).1
          hnr).trans (div_le_self (periodogramBiasBound_nonneg k X P) (by exact_mod_cast hT)))))
        (norm_le_torusNormSup hg (mem_torusBox_of_mem_fGrid hT (mem_filter.mp hθ).1))
        (norm_nonneg _) (add_nonneg (cumulantZeroNorm_nonneg k X P)
          (periodogramBiasBound_nonneg k X P))
    · simpa [nonResonantIndicator_of_neg hnr] using hB₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  rw [hint_eq, norm_mul, norm_pow, show ‖(2 * (Real.pi : ℂ) / ((T : ℝ) : ℂ))‖ = 2 * Real.pi / T by
    simp [abs_of_pos Real.pi_pos]]
  refine ((mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq
    (by simp))) (by positivity)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard_bnd : ((bndGrid T k).card : ℝ) ≤ k * (T : ℝ) ^ (k - 1)) hB₀)
    (by positivity))).trans_eq ?_
  dsimp only [B₀]; rw [div_pow, show (T : ℝ) ^ k = (T : ℝ) ^ (k - 1) * T by
    rw [← pow_succ, Nat.sub_add_cancel hk]]; field_simp [hT_pos.ne']

/-- Uniform `O(T^{-2})` `L²` bound on `Im(polyspectralMeanEst)` for Hermitian weights `g`. -/
theorem exists_bound_integral_im_polyspectralMeanEst_sq (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * (k + 1) → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hg_herm : IsHermitianWeight g) (hg_bdd : IsBoundedOnTorus g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      ∫ ω, (polyspectralMeanEst T X g ω).im ^ 2 ∂P ≤ C / (T : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, le_rfl, fun T _ ↦ ?_⟩; simp [polyspectralMeanEst_zero_order_im_eq_zero X hg_herm]
  let C₁ := (2 * Real.pi) ^ k * (k : ℝ) *
    ((cumulantZeroNorm k X P + periodogramBiasBound k X P) * torusNormSup g)
  let C₂ := polyspectralCumulantBound 2 k X P (fun _ ↦ g) * (k : ℝ)
  refine ⟨C₁ ^ 2 + C₂, add_nonneg (sq_nonneg C₁)
    (mul_nonneg (polyspectralCumulantBound_nonneg _ _ _ _ _) (Nat.cast_nonneg k)), fun T hT ↦ ?_⟩
  let M_bnd := sliceMeanEst (bndGrid T k) T X g
  have hM_mem : MemLp M_bnd (2 : ℝ≥0∞) P := (memLp_finsetSum _ fun θ _ ↦
    ((memLp_higherPeriodogram (by omega : 1 ≤ 2) (fun t ↦ hX.memLp t) T θ).mul_const _).mul_const
    _).const_mul _
  have him_le : ∫ ω, (polyspectralMeanEst T X g ω).im ^ 2 ∂P ≤ ∫ ω, ‖M_bnd ω‖ ^ 2 ∂P := by
    rw [show (fun ω ↦ (polyspectralMeanEst T X g ω).im ^ 2) = fun ω ↦ (M_bnd ω).im ^ 2 from
      funext fun ω ↦ by rw [polyspectralMeanEst_im_eq_boundary hT X hg_herm ω]; rfl]
    refine integral_mono (Complex.imCLM.comp_memLp' hM_mem).integrable_sq hM_mem.norm.integrable_sq
      fun ω ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg (M_bnd ω).re]
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  let Z : Fin 2 → Ω → ℂ := fun a ω ↦ if sgn a then conj (M_bnd ω) else M_bnd ω
  have hZ_pair : complexJointCumulant univ Z P =
      (∫ ω, M_bnd ω * conj (M_bnd ω) ∂P) - (∫ ω, M_bnd ω ∂P) * (∫ ω, conj (M_bnd ω) ∂P) := by
    rw [show (univ : Finset (Fin 2)) = {0, 1} by decide,
      complexJointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]; simp [Z, sgn]
  have hnorm_eq : ‖∫ ω, M_bnd ω * conj (M_bnd ω) ∂P‖ = ∫ ω, ‖M_bnd ω‖ ^ 2 ∂P := by
    rw [show (fun ω ↦ M_bnd ω * conj (M_bnd ω)) = fun ω ↦ ((‖M_bnd ω‖ ^ 2 : ℝ) : ℂ) from
        funext fun ω ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow],
      integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hcov_bnd : ‖complexJointCumulant univ Z P‖ ≤ C₂ / (T : ℝ) ^ 2 := by
    have hle := norm_complexJointCumulant_sliceMeanEst_le (r := 2) (E_bound := (k : ℝ) * (T : ℝ) ^
      (2 * k)) (by omega) hT hmean hX hh sgn (fun _ ↦ g) (fun _ ↦ hg_bdd) (fun _ ↦ bndGrid T k)
      (fun _ ↦ filter_subset _ _) fun ν hν S Sol hSol_sub hcond ↦ by
        by_cases hSu : S = univ
        · subst hSu; simpa [Fintype.card_coe] using (Nat.cast_le (α := ℝ)).mpr
            (card_resonantGrid_boundary_mul_pow_le hT sgn (mem_filter.mp hν).2.1 Sol hSol_sub
              (fun θ hθ ↦ (hcond θ hθ).1) fun θ hθ B hB ↦ (hcond θ hθ).2 ⟨B, hB⟩ (mem_univ _))
        · exact_mod_cast (card_resonantGrid_mul_pow_le_of_ne_univ (by omega) hT sgn
            (mem_filter.mp hν).2.1 hSu Sol (fun θ hθ ↦ Fintype.mem_piFinset.mpr fun a ↦
              (mem_filter.mp (Fintype.mem_piFinset.mp (hSol_sub hθ) a)).1)
            fun θ hθ B hBS ↦ (hcond θ hθ).2 B hBS).trans
            (by simpa using Nat.mul_le_mul_right (T ^ (2 * k)) hk)
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    refine hle.trans_eq ?_; dsimp only [C₂]
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; field_simp [hT_pos.ne']
  have hmean_bnd := norm_integral_boundaryMeanEst_le hk hX hh g hg_bdd T hT
  have hmul_bnd : ‖(∫ ω, M_bnd ω ∂P) * ∫ ω, conj (M_bnd ω) ∂P‖ ≤ (C₁ / (T : ℝ)) ^ 2 := by
    simpa [integral_conj, Complex.norm_conj, sq] using (norm_mul_le _ _).trans (mul_le_mul
      hmean_bnd (by simpa [integral_conj, Complex.norm_conj] using hmean_bnd) (norm_nonneg _)
      ((norm_nonneg _).trans hmean_bnd))
  refine (him_le.trans (le_trans (le_of_eq (by rw [← hnorm_eq, hZ_pair, sub_add_cancel]))
    ((norm_add_le _ _).trans (add_le_add hcov_bnd hmul_bnd)))).trans_eq (by rw [div_pow]; ring)

/-- Convergence in probability to `0` of `√T · Im(polyspectralMeanEst T X g)`:
for every `ε > 0`, `P(|√T · Im M̂| ≥ ε) → 0` as `T → ∞`. -/
theorem tendsto_measureReal_abs_im_sqrt_polyspectralMeanEst {k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hmean : IsZeroMean X P) (hX : IsMomentStationaryUpTo (2 * (k + 1)) X P)
    (hh : ∀ m : ℕ, 2 ≤ m → m ≤ 2 * (k + 1) → HasAssumptionA m X P)
    {g : (Fin k → ℝ) → ℂ} (hg_herm : IsHermitianWeight g) (hg_bdd : IsBoundedOnTorus g)
    {ε : ℝ} (hε : 0 < ε) : Tendsto
      (fun T : ℕ ↦ P.real {ω | ε ≤ |√(T : ℝ) * (polyspectralMeanEst T X g ω).im|}) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_bound_integral_im_polyspectralMeanEst_sq k hmean hX hh hg_herm hg_bdd
  have hbound (T : ℕ) (hT : 1 ≤ T) : P.real {ω | ε ≤ |√(T : ℝ) *
      (polyspectralMeanEst T X g ω).im|} ≤ (C / ε ^ 2) * (T : ℝ)⁻¹ := by
    let f ω := √(T : ℝ) * (polyspectralMeanEst T X g ω).im
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg (f _))
      ((Complex.imCLM.comp_memLp' (memLp_polyspectralMeanEst (by omega : 1 ≤ 2)
        (fun t ↦ hX.memLp t) T g)).const_mul √(T : ℝ)).integrable_sq (ε ^ 2)
    have hmr : P.real {ω | ε ≤ |f ω|} ≤ P.real {ω | ε ^ 2 ≤ f ω ^ 2} := measureReal_mono
      (fun ω (hω : ε ≤ |f ω|) ↦ (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _))
      (measure_ne_top P _)
    have hsq : ∫ ω, f ω ^ 2 ∂P ≤ C * (T : ℝ)⁻¹ := by
      simp_rw [f, mul_pow, Real.sq_sqrt hT_pos.le, integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hC T hT) hT_pos.le).trans_eq (by field_simp [hT_pos.ne'])
    refine ((le_div_iff₀' (sq_pos_of_pos hε)).mpr ((mul_le_mul_of_nonneg_left hmr
      (sq_nonneg ε)).trans ((by simpa [f] using hmarkov : ε ^ 2 * P.real {ω | ε ^ 2 ≤ f ω ^ 2} ≤
        ∫ ω, f ω ^ 2 ∂P).trans hsq))).trans_eq (by ring)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using squeeze_zero'
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ((eventually_ge_atTop 1).mono hbound)
      ((mul_zero (C / ε ^ 2)) ▸ (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C / ε ^ 2))
end ImaginaryDecay

end Papers.arxiv_2410_15187
