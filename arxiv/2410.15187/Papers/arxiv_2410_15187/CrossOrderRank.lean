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
public import Papers.arxiv_2410_15187.AsympCov

/-!
# Cross-Order Bipartite Incidence Rank and Constrained Sub-Manifold Bounds (`arXiv:2410.15187v1`)

Generalizes the `ZMod T` bipartite incidence spanning-forest rank argument to unequal row widths
`Fin (k₁ + 1) ⊕ Fin (k₂ + 1)` relative to `twoRowFinpartition` for Proposition 2
(`\label{proof:prop2}`) and Corollary 1 (`\label{proof:corr1}`) under standard Lean axioms:
* `crossIncidentEdges`, `crossIncidenceGraph`, `IsCrossPeelList`, `zmod_eq_zero_of_isCrossPeelList`;
* Non-maximal (`S ≠ univ`) resonance bound `Sol.card * T^|S| ≤ T^{k₁ + k₂}`;
* Maximal (`S = univ`) resonance dichotomy forcing `IsMixedTwoRowPartition ν` on non-resonant
  grid pairs (`Sol.card * T^|ν.parts| ≤ T^{k₁ + k₂ + 1}`);
* `O(T⁻¹)` slice bound on congruent Fourier-grid pairs hitting proper resonant sub-manifolds.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Finset ProbabilityTheory
open scoped BigOperators

section CrossOrderIncidenceRank

private abbrev CrossCell (k₁ k₂ : ℕ) := Fin (k₁ + 1) ⊕ Fin (k₂ + 1)
private abbrev CrossPart (k₁ k₂ : ℕ) := Finpartition (univ : Finset (CrossCell k₁ k₂))
private noncomputable abbrev fGrid (T k : ℕ) :=
  Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T

/-- Row index (`0` for row `k₁ + 1`, `1` for row `k₂ + 1`) of a cell in
`Fin (k₁ + 1) ⊕ Fin (k₂ + 1)`. -/
def crossRowIdx {k₁ k₂ : ℕ} : Fin (k₁ + 1) ⊕ Fin (k₂ + 1) → Fin 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

@[simp] theorem crossRowIdx_inl {k₁ k₂ : ℕ} (c : Fin (k₁ + 1)) :
    crossRowIdx (k₁ := k₁) (k₂ := k₂) (Sum.inl c) = 0 := rfl

@[simp] theorem crossRowIdx_inr {k₁ k₂ : ℕ} (d : Fin (k₂ + 1)) :
    crossRowIdx (k₁ := k₁) (k₂ := k₂) (Sum.inr d) = 1 := rfl

/-- Edges of `Fin (k₁ + 1) ⊕ Fin (k₂ + 1)` incident to vertex `v : Fin 2 ⊕ ν.parts`. -/
def crossIncidentEdges {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
    Fin 2 ⊕ ν.parts → Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))
  | Sum.inl 0 => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  | Sum.inl 1 => Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  | Sum.inr B => B.1

theorem crossIncidentEdges_inl_zero {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
    crossIncidentEdges ν (Sum.inl 0) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl

theorem crossIncidentEdges_inl_one {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) :
    crossIncidentEdges ν (Sum.inl 1) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl

theorem crossIncidentEdges_inr {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))) (B : ν.parts) :
    crossIncidentEdges ν (Sum.inr B) = B.1 := rfl

theorem mem_crossIncidentEdges_iff {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    {v : Fin 2 ⊕ ν.parts} {e : Fin (k₁ + 1) ⊕ Fin (k₂ + 1)} :
    e ∈ crossIncidentEdges ν v ↔
      v = Sum.inl (crossRowIdx e) ∨ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ := by
  rcases v with a | B
  · fin_cases a <;> cases e <;>
      simp [crossIncidentEdges_inl_zero, crossIncidentEdges_inl_one]
  · simp only [crossIncidentEdges_inr, Sum.inr.injEq, Subtype.ext_iff, reduceCtorEq, false_or]
    exact ⟨fun h ↦ (ν.part_eq_of_mem B.2 h).symm, fun h ↦ h ▸ ν.mem_part_self.mpr (mem_univ e)⟩

/-- Bipartite incidence graph on `Fin 2 ⊕ ν.parts` induced by allowed edges `E_avail`. -/
def crossIncidenceGraph {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    (E_avail : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) :
    SimpleGraph (Fin 2 ⊕ ν.parts) where
  Adj u v := ∃ e ∈ E_avail,
    (u = Sum.inl (crossRowIdx e) ∧ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩) ∨
    (v = Sum.inl (crossRowIdx e) ∧ u = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.elim (fun h ↦ Sum.inl_ne_inr (h.1.symm.trans h.2))
    (fun h ↦ Sum.inl_ne_inr (h.1.symm.trans h.2))⟩

theorem crossIncidenceGraph_adj_iff {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    (E_avail : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) (u v : Fin 2 ⊕ ν.parts) :
    (crossIncidenceGraph ν E_avail).Adj u v ↔ ∃ e ∈ E_avail,
      (u = Sum.inl (crossRowIdx e) ∧ v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩) ∨
      (v = Sum.inl (crossRowIdx e) ∧ u = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩) :=
  Iff.rfl

/-- Inductive spanning-forest peeling chain on `Fin 2 ⊕ ν.parts` over `E_avail`. -/
def IsCrossPeelList {k₁ k₂ : ℕ}
    (ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))))
    (E_avail : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) :
    Finset (Fin 2 ⊕ ν.parts) →
      List ((Fin 2 ⊕ ν.parts) × (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))) → Prop
  | C, [] => C = univ
  | C, (v, e) :: rest => v ∉ C ∧ e ∈ E_avail ∧
    ((v = Sum.inl (crossRowIdx e) ∧ Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∈ C) ∨
     (v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∧ Sum.inl (crossRowIdx e) ∈ C)) ∧
    IsCrossPeelList ν E_avail (insert v C) rest

theorem exists_crossPeelList_of_connected {k₁ k₂ : ℕ}
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    {E_avail : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))}
    (hconn : (crossIncidenceGraph ν E_avail).Connected)
    (C₀ : Finset (Fin 2 ⊕ ν.parts)) (hC₀ : C₀.Nonempty) :
    ∃ L, IsCrossPeelList ν E_avail C₀ L ∧
      L.length = Fintype.card (Fin 2 ⊕ ν.parts) - C₀.card := by
  suffices ∀ n (C : Finset (Fin 2 ⊕ ν.parts)), C.Nonempty →
      Fintype.card (Fin 2 ⊕ ν.parts) - C.card = n →
      ∃ L, IsCrossPeelList ν E_avail C L ∧ L.length = n from this _ C₀ hC₀ rfl
  intro n; induction n with
  | zero =>
    intro C _ hC
    exact ⟨[], eq_univ_of_card _ ((card_le_univ C).antisymm (by omega)), rfl⟩
  | succ m ih =>
    intro C ⟨x, hx⟩ hCm
    have hCu : C ≠ univ := fun h ↦ by rw [h, card_univ] at hCm; omega
    obtain ⟨y, hy⟩ := exists_of_ssubset (ssubset_univ_iff.mpr hCu)
    have hstep : ∀ {u v}, (crossIncidenceGraph ν E_avail).Walk u v → u ∈ C → v ∉ C →
        ∃ v ∉ C, ∃ e ∈ E_avail,
          (v = Sum.inl (crossRowIdx e) ∧ Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∈ C) ∨
          (v = Sum.inr ⟨ν.part e, ν.part_mem.mpr (mem_univ e)⟩ ∧ Sum.inl (crossRowIdx e) ∈ C) := by
      intro u v p; induction p with
      | nil => exact absurd
      | @cons _ z _ hadj _ ihp =>
        intro hu hnv; by_cases hz : z ∈ C; · exact ihp hz hnv
        rcases (crossIncidenceGraph_adj_iff _ _ _ _).mp hadj with ⟨e, he, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
        exacts [⟨z, hz, e, he, .inr ⟨h₂, h₁ ▸ hu⟩⟩, ⟨z, hz, e, he, .inl ⟨h₁, h₂ ▸ hu⟩⟩]
    obtain ⟨v, hv, e, he, hs⟩ := hstep (hconn x y).some hx hy.2
    obtain ⟨L, hL, hl⟩ := ih (insert v C) (insert_nonempty v C)
      (by have := card_insert_of_notMem hv; omega)
    exact ⟨(v, e) :: L, ⟨hv, he, hs, hL⟩, by simp [hl]⟩

private lemma crossPeelList_nodup_and_subset {k₁ k₂ : ℕ} {ν : CrossPart k₁ k₂}
    {E : Finset (CrossCell k₁ k₂)} :
    ∀ {C : Finset (Fin 2 ⊕ ν.parts)}
      {L : List ((Fin 2 ⊕ ν.parts) × CrossCell k₁ k₂)},
    IsCrossPeelList ν E C L → (L.map Prod.snd).Nodup ∧ (L.map Prod.snd).toFinset ⊆ E ∧
      ∀ p ∈ L, p.1 ∉ C ∧ p.2 ∈ crossIncidentEdges ν p.1
  | _, [], _ => by simp
  | C, (v, e) :: rest, ⟨hvC, he, hs, hrest⟩ => by
    obtain ⟨hnd, hsub, hvnot⟩ := crossPeelList_nodup_and_subset hrest
    have he_not : e ∉ rest.map Prod.snd := fun hm ↦ by
      obtain ⟨⟨v', e'⟩, hp, hee'⟩ := List.mem_map.mp hm
      obtain ⟨hv', hi⟩ := hvnot _ hp
      dsimp only at hee' hv' hi; subst hee'
      rcases (mem_crossIncidentEdges_iff ν).mp hi with hi' | hi' <;>
        rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rw [hi', ← hs1] at hv'; exact hv' (mem_insert_self _ _)
      · rw [hi'] at hv'; exact hv' (mem_insert_of_mem hs2)
      · rw [hi'] at hv'; exact hv' (mem_insert_of_mem hs2)
      · rw [hi', ← hs1] at hv'; exact hv' (mem_insert_self _ _)
    refine ⟨List.nodup_cons.mpr ⟨he_not, hnd⟩, ?_, fun q hq ↦ (List.mem_cons.mp hq).elim
      (fun hq ↦ hq ▸ ⟨hvC, (mem_crossIncidentEdges_iff ν).mpr (hs.elim (.inl ·.1) (.inr ·.1))⟩)
      fun hq ↦ ⟨fun hqC ↦ (hvnot q hq).1 (mem_insert_of_mem hqC), (hvnot q hq).2⟩⟩
    simpa [List.toFinset_cons] using insert_subset_iff.mpr ⟨he, hsub⟩

/-- Indecomposability relative to `twoRowFinpartition` yields connectivity of
`crossIncidenceGraph ν univ`. -/
theorem connected_crossIncidenceGraph_univ {k₁ k₂ : ℕ}
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    (hind : IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) ν) :
    (crossIncidenceGraph ν univ).Connected := by
  obtain ⟨S₀, hS₀, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩ :=
    (isIndecomposablePartition_twoRowFinpartition_iff (Nat.succ_pos k₁) (Nat.succ_pos k₂) ν).mp hind
  let b₀ : ν.parts := ⟨S₀, hS₀⟩
  have hadj (e : CrossCell k₁ k₂) (B : ν.parts) (heB : e ∈ B.1) :
      (crossIncidenceGraph ν univ).Adj (Sum.inl (crossRowIdx e)) (Sum.inr B) :=
    ⟨e, mem_univ _, Or.inl ⟨rfl, congrArg Sum.inr (Subtype.ext (ν.part_eq_of_mem B.2 heB).symm)⟩⟩
  have h01 : (crossIncidenceGraph ν univ).Reachable (Sum.inl 0) (Sum.inl 1) :=
    (hadj (Sum.inl c₀) b₀ hc₀).reachable.trans (hadj (Sum.inr d₀) b₀ hd₀).reachable.symm
  have hreach : ∀ x : Fin 2 ⊕ ν.parts, (crossIncidenceGraph ν univ).Reachable (Sum.inl 0) x
    | Sum.inl 0 => .refl _
    | Sum.inl 1 => h01
    | Sum.inr B =>
      let ⟨e, heB⟩ := ν.nonempty_of_mem_parts B.2
      match e, heB with
      | Sum.inl c, heB => (hadj (Sum.inl c) B heB).reachable
      | Sum.inr d, heB => h01.trans (hadj (Sum.inr d) B heB).reachable
  have : Nonempty (Fin 2 ⊕ ν.parts) := ⟨Sum.inl 0⟩
  exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Peelable-forest rank vanishing over `ZMod T` for `Fin 2 ⊕ ν.parts`. -/
theorem zmod_eq_zero_of_isCrossPeelList {k₁ k₂ T : ℕ}
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    {E_avail : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1))} :
    ∀ {C : Finset (Fin 2 ⊕ ν.parts)}
      {L : List ((Fin 2 ⊕ ν.parts) × (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))},
      (z : (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)) → ZMod T) → IsCrossPeelList ν E_avail C L →
      (∀ v ∉ C, ∑ e ∈ crossIncidentEdges ν v, z e = 0) →
      (∀ e ∉ (L.map Prod.snd).toFinset, z e = 0) → ∀ e, z e = 0
  | _, [], z, _, _, hz => fun e ↦ hz e (by simp)
  | C, (v, e₀) :: rest, z, ⟨hvC, _, hs, hrest⟩, hv0, he0 => by
    let z' := Function.update z e₀ 0
    have hv' : ∀ v' ∉ insert v C, ∑ e ∈ crossIncidentEdges ν v', z' e = 0 := fun v' hv' ↦ by
      have hne : e₀ ∉ crossIncidentEdges ν v' := fun hi ↦ by
        rcases (mem_crossIncidentEdges_iff ν).mp hi with rfl | rfl <;>
          rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
        exacts [hv' (mem_insert_self _ _), hv' (mem_insert_of_mem h),
          hv' (mem_insert_of_mem h), hv' (mem_insert_self _ _)]
      rw [sum_congr rfl fun e _ ↦ Function.update_of_ne (by rintro rfl; exact hne ‹_›) 0 z]
      exact hv0 v' fun h ↦ hv' (mem_insert_of_mem h)
    have hzne : ∀ e, e ≠ e₀ → z e = 0 := fun e h ↦ by
      simpa [z', h] using zmod_eq_zero_of_isCrossPeelList z' hrest hv'
        (fun x hx ↦ if hxe : x = e₀ then by simp [z', hxe]
          else (Function.update_of_ne hxe 0 z).trans (he0 x fun hm ↦ hx (by simpa [hxe] using hm)))
        e
    have hvs := hv0 v hvC
    rw [← add_sum_erase (crossIncidentEdges ν v) z ((mem_crossIncidentEdges_iff ν).mpr
        (hs.elim (.inl ·.1) (.inr ·.1))),
      sum_eq_zero fun e he ↦ hzne e (ne_of_mem_erase he), add_zero] at hvs
    exact fun e ↦ if h : e = e₀ then h ▸ hvs else hzne e h

/-- Signed augmented angular frequency on `Fin (k₁ + 1) ⊕ Fin (k₂ + 1)` with row signs `sgn`. -/
def crossSignedFreq {k₁ k₂ : ℕ} (sgn : Fin 2 → Bool)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) : Fin (k₁ + 1) ⊕ Fin (k₂ + 1) → ℝ :=
  Sum.elim
    (fun c ↦ (if sgn 0 then (-1 : ℝ) else 1) * zeroSumAugment θ c)
    (fun d ↦ (if sgn 1 then (-1 : ℝ) else 1) * zeroSumAugment ω d)

theorem crossSignedFreq_def {k₁ k₂ : ℕ} (sgn : Fin 2 → Bool)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) :
    crossSignedFreq sgn θ ω = Sum.elim
      (fun c ↦ (if sgn 0 then (-1 : ℝ) else 1) * zeroSumAugment θ c)
      (fun d ↦ (if sgn 1 then (-1 : ℝ) else 1) * zeroSumAugment ω d) := rfl

@[simp] theorem crossSignedFreq_inl {k₁ k₂ : ℕ} (sgn : Fin 2 → Bool)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) (c : Fin (k₁ + 1)) :
    crossSignedFreq sgn θ ω (Sum.inl c) =
      (if sgn 0 then (-1 : ℝ) else 1) * zeroSumAugment θ c := rfl

@[simp] theorem crossSignedFreq_inr {k₁ k₂ : ℕ} (sgn : Fin 2 → Bool)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) (d : Fin (k₂ + 1)) :
    crossSignedFreq sgn θ ω (Sum.inr d) =
      (if sgn 1 then (-1 : ℝ) else 1) * zeroSumAugment ω d := rfl

/-- `ZMod T`-valued signed Fourier-grid edge weight on `Fin (k₁ + 1) ⊕ Fin (k₂ + 1)`. -/
noncomputable def crossGridZMod {k₁ k₂ : ℕ} (T : ℕ) (sgn : Fin 2 → Bool)
    (θ : Fin k₁ → ℝ) (ω : Fin k₂ → ℝ) : Fin (k₁ + 1) ⊕ Fin (k₂ + 1) → ZMod T :=
  Sum.elim
    (fun c ↦ (if sgn 0 then (-1 : ZMod T) else 1) *
      (Int.floor (zeroSumAugment θ c * (T : ℝ) / (2 * Real.pi)) : ZMod T))
    (fun d ↦ (if sgn 1 then (-1 : ZMod T) else 1) *
      (Int.floor (zeroSumAugment ω d * (T : ℝ) / (2 * Real.pi)) : ZMod T))

private lemma zeroSumAugment_grid_eq {k T : ℕ} (hT : 1 ≤ T) {θ : Fin k → ℝ} (hθ : θ ∈ fGrid T k) :
    ∃ ℓ : Fin k → fourierGridIdx T,
      (∀ j, θ j = angularFourierFreq T (ℓ j).1) ∧
      (∀ j, ⌊zeroSumAugment θ j.castSucc * T / (2 * Real.pi)⌋ = (ℓ j).1) ∧
      ⌊zeroSumAugment θ (Fin.last k) * T / (2 * Real.pi)⌋ = -∑ j, (ℓ j).1 ∧
      ∀ j, zeroSumAugment θ j =
        2 * Real.pi * ((⌊zeroSumAugment θ j * T / (2 * Real.pi)⌋ : ℤ) : ℝ) / T := by
  have h1 (j : Fin k) : ∃ ℓ : fourierGridIdx T, θ j = angularFourierFreq T ℓ.1 :=
    let ⟨ℓ, hℓ, hE⟩ := mem_image.mp (angularFourierGrid_def T ▸ Fintype.mem_piFinset.mp hθ j)
    ⟨⟨ℓ, hℓ⟩, hE.symm⟩
  choose ℓ hℓ using h1
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc₀ (m : ℤ) : ⌊2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi)⌋ = m := by
    rw [show 2 * Real.pi * (m : ℝ) / T * T / (2 * Real.pi) = m by
      field_simp [hT_ne, Real.two_pi_pos.ne'], Int.floor_intCast]
  have hcast j : zeroSumAugment θ j.castSucc = 2 * Real.pi * ((ℓ j).1 : ℝ) / T := by
    rw [zeroSumAugment_castSucc, hℓ j, angularFourierFreq_def]
  have hlast : zeroSumAugment θ (Fin.last k) = 2 * Real.pi * ((-∑ j, (ℓ j).1 : ℤ) : ℝ) / T := by
    rw [zeroSumAugment_last, sum_congr rfl fun j _ ↦ hℓ j]
    simp_rw [angularFourierFreq_def, ← sum_div, ← mul_sum]; push_cast; ring
  exact ⟨ℓ, hℓ, fun j ↦ by rw [hcast j, hc₀], by rw [hlast, hc₀],
    Fin.lastCases (by rw [hlast, hc₀]) fun j ↦ by rw [hcast j, hc₀]⟩

private lemma crossGridZMod_row_sum_eq_zero {k₁ k₂ T : ℕ} (hT : 1 ≤ T) (sgn : Fin 2 → Bool)
    (ν : CrossPart k₁ k₂) {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ}
    (hθ : θ ∈ fGrid T k₁) (hω : ω ∈ fGrid T k₂) (a : Fin 2) :
    ∑ e ∈ crossIncidentEdges ν (Sum.inl a), crossGridZMod T sgn θ ω e = 0 := by
  fin_cases a
  · change ∑ e ∈ crossIncidentEdges ν (Sum.inl 0), crossGridZMod T sgn θ ω e = 0
    obtain ⟨_, _, hc, hl, _⟩ := zeroSumAugment_grid_eq hT hθ
    rw [crossIncidentEdges_inl_zero, sum_map]
    simp only [Function.Embedding.coeFn_mk, crossGridZMod, Sum.elim_inl, Fin.sum_univ_castSucc,
      hl, hc]
    by_cases hs : sgn 0 <;> simp [hs, sum_neg_distrib]
  · change ∑ e ∈ crossIncidentEdges ν (Sum.inl 1), crossGridZMod T sgn θ ω e = 0
    obtain ⟨_, _, hc, hl, _⟩ := zeroSumAugment_grid_eq hT hω
    rw [crossIncidentEdges_inl_one, sum_map]
    simp only [Function.Embedding.coeFn_mk, crossGridZMod, Sum.elim_inr, Fin.sum_univ_castSucc,
      hl, hc]
    by_cases hs : sgn 1 <;> simp [hs, sum_neg_distrib]

private lemma crossGridZMod_block_sum_eq_zero {k₁ k₂ T : ℕ} (hT : 1 ≤ T) (sgn : Fin 2 → Bool)
    {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ} (hθ : θ ∈ fGrid T k₁) (hω : ω ∈ fGrid T k₂)
    {B : Finset (CrossCell k₁ k₂)}
    (hres : ∃ m : ℤ, ∑ e ∈ B, crossSignedFreq sgn θ ω e = 2 * Real.pi * (m : ℝ)) :
    ∑ e ∈ B, crossGridZMod T sgn θ ω e = 0 := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haug₁ c := (zeroSumAugment_grid_eq hT hθ).choose_spec.2.2.2 c
  have haug₂ d := (zeroSumAugment_grid_eq hT hω).choose_spec.2.2.2 d
  let m : CrossCell k₁ k₂ → ℤ
    | Sum.inl c => (if sgn 0 then -1 else 1) * ⌊zeroSumAugment θ c * (T : ℝ) / (2 * Real.pi)⌋
    | Sum.inr d => (if sgn 1 then -1 else 1) * ⌊zeroSumAugment ω d * (T : ℝ) / (2 * Real.pi)⌋
  have hm_f (e : CrossCell k₁ k₂) :
      crossSignedFreq sgn θ ω e = 2 * Real.pi * (m e : ℝ) / T := by
    rcases e with c | d
    · rw [crossSignedFreq_inl, haug₁ c]; dsimp only [m]; split_ifs <;> push_cast <;> ring
    · rw [crossSignedFreq_inr, haug₂ d]; dsimp only [m]; split_ifs <;> push_cast <;> ring
  obtain ⟨q, hq⟩ := hres
  have hq_int : ∑ e ∈ B, m e = (T : ℤ) * q := by
    apply Int.cast_injective (α := ℝ)
    simp_rw [hm_f, ← sum_div, ← mul_sum] at hq
    rw [div_eq_iff hT_ne] at hq
    push_cast
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  simp_rw [show ∀ e, crossGridZMod T sgn θ ω e = (m e : ZMod T) by
      rintro (c | d) <;> simp only [m, crossGridZMod, Sum.elim_inl, Sum.elim_inr, Int.cast_mul] <;>
        split_ifs <;> simp,
    ← Int.cast_sum, hq_int, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

private lemma injOn_crossGridZMod {k₁ k₂ T : ℕ} [NeZero T] (hT : 1 ≤ T) (sgn : Fin 2 → Bool) :
    Set.InjOn (fun p : (Fin k₁ → ℝ) × (Fin k₂ → ℝ) ↦ crossGridZMod T sgn p.1 p.2)
      {p | p.1 ∈ fGrid T k₁ ∧ p.2 ∈ fGrid T k₂} := by
  rintro ⟨θ₁, ω₁⟩ ⟨hθ₁, hω₁⟩ ⟨θ₂, ω₂⟩ ⟨hθ₂, hω₂⟩ hEq
  obtain ⟨ℓ₁, hℓ₁, hc₁, _, _⟩ := zeroSumAugment_grid_eq hT hθ₁
  obtain ⟨ℓ₂, hℓ₂, hc₂, _, _⟩ := zeroSumAugment_grid_eq hT hθ₂
  obtain ⟨m₁, hm₁, hd₁, _, _⟩ := zeroSumAugment_grid_eq hT hω₁
  obtain ⟨m₂, hm₂, hd₂, _, _⟩ := zeroSumAugment_grid_eq hT hω₂
  ext j
  · have hc := congrFun hEq (Sum.inl j.castSucc)
    simp only [crossGridZMod, Sum.elim_inl, hc₁, hc₂] at hc
    have hzm : ((ℓ₁ j).1 : ZMod T) = ((ℓ₂ j).1 : ZMod T) := by
      cases hs : sgn 0 <;>
        simpa only [hs, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul, neg_inj] using hc
    rw [← fourierGridIdxEquivZMod_apply, ← fourierGridIdxEquivZMod_apply] at hzm
    rw [hℓ₁ j, hℓ₂ j, fourierGridIdxEquivZMod.injective hzm]
  · have hd := congrFun hEq (Sum.inr j.castSucc)
    simp only [crossGridZMod, Sum.elim_inr, hd₁, hd₂] at hd
    have hzm : ((m₁ j).1 : ZMod T) = ((m₂ j).1 : ZMod T) := by
      cases hs : sgn 1 <;>
        simpa only [hs, ↓reduceIte, Bool.false_eq_true, neg_one_mul, one_mul, neg_inj] using hd
    rw [← fourierGridIdxEquivZMod_apply, ← fourierGridIdxEquivZMod_apply] at hzm
    rw [hm₁ j, hm₂ j, fourierGridIdxEquivZMod.injective hzm]

private lemma card_parts_le_add_one {k₁ k₂ : ℕ} {ν : CrossPart k₁ k₂}
    (hind : IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) ν) :
    ν.parts.card ≤ k₁ + k₂ + 1 := by
  obtain ⟨S₀, hS₀, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩ :=
    (isIndecomposablePartition_twoRowFinpartition_iff (Nat.succ_pos k₁) (Nat.succ_pos k₂) ν).mp hind
  have h2 : 2 ≤ S₀.card :=
    (card_pair Sum.inl_ne_inr).symm.trans_le
      (card_le_card (insert_subset_iff.mpr ⟨hc₀, singleton_subset_iff.mpr hd₀⟩))
  have hsum : ν.parts.card + 1 ≤ ∑ B ∈ ν.parts, B.card := by
    rw [← add_sum_erase ν.parts Finset.card hS₀]
    have hpos : ∀ B ∈ ν.parts.erase S₀, 1 ≤ B.card := fun B hB ↦
      one_le_card.mpr (ν.nonempty_of_mem_parts (erase_subset _ _ hB))
    have hsum1 : (ν.parts.erase S₀).card ≤ ∑ B ∈ ν.parts.erase S₀, B.card :=
      (by simp : (ν.parts.erase S₀).card = ∑ _B ∈ ν.parts.erase S₀, 1) ▸ sum_le_sum hpos
    rw [card_erase_of_mem hS₀] at hsum1
    have := one_le_card.mpr ⟨S₀, hS₀⟩
    omega
  have htot := ν.sum_card_parts
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin] at htot
  omega

private lemma card_crossResonant_frontier_le {k₁ k₂ T : ℕ} [NeZero T] (hT : 1 ≤ T)
    (sgn : Fin 2 → Bool) {ν : CrossPart k₁ k₂}
    (hconn : (crossIncidenceGraph ν univ).Connected)
    (C₀ : Finset (Fin 2 ⊕ ν.parts)) (hC₀ : C₀.Nonempty)
    (Sol : Finset ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)))
    (hSol_sub : Sol ⊆ fGrid T k₁ ×ˢ fGrid T k₂)
    (hblk : ∀ p ∈ Sol, ∀ B : ν.parts, Sum.inr B ∉ C₀ →
      ∃ m : ℤ, ∑ e ∈ B.1, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * m) :
    Sol.card ≤ T ^ (k₁ + k₂ + 2 - (2 + ν.parts.card - C₀.card)) ∧
      2 + ν.parts.card - C₀.card ≤ k₁ + k₂ + 2 := by
  obtain ⟨L, hL, hlen⟩ := exists_crossPeelList_of_connected hconn C₀ hC₀
  obtain ⟨hnd, _, _⟩ := crossPeelList_nodup_and_subset hL
  let T₀ := (L.map Prod.snd).toFinset
  let E_free := (univ : Finset (CrossCell k₁ k₂)) \ T₀
  have hT₀_card : T₀.card = 2 + ν.parts.card - C₀.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_coe]
  have hE : E_free.card = k₁ + k₂ + 2 - (2 + ν.parts.card - C₀.card) := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, hT₀_card]; congr 1; omega
  refine ⟨hE ▸ (card_image_of_injOn (f := fun p (e : E_free) ↦ crossGridZMod T sgn p.1 p.2 e.1)
      fun p₁ h₁ p₂ h₂ hfeq ↦ ?_).symm.trans_le ((card_le_univ _).trans_eq (by simp [ZMod.card])),
    le_trans (hT₀_card ▸ card_le_univ T₀) (by simp; omega)⟩
  obtain ⟨hθ₁, hω₁⟩ := mem_product.mp (hSol_sub h₁)
  obtain ⟨hθ₂, hω₂⟩ := mem_product.mp (hSol_sub h₂)
  exact injOn_crossGridZMod hT sgn ⟨hθ₁, hω₁⟩ ⟨hθ₂, hω₂⟩ <| funext fun e ↦ sub_eq_zero.mp <|
    zmod_eq_zero_of_isCrossPeelList
      (fun e ↦ crossGridZMod T sgn p₁.1 p₁.2 e - crossGridZMod T sgn p₂.1 p₂.2 e) hL
      (fun
        | Sum.inl a, _ => by
          simp only [sum_sub_distrib, sub_eq_zero,
            crossGridZMod_row_sum_eq_zero hT sgn ν hθ₁ hω₁ a,
            crossGridZMod_row_sum_eq_zero hT sgn ν hθ₂ hω₂ a]
        | Sum.inr B, hv => by
          simp only [crossIncidentEdges_inr, sum_sub_distrib, sub_self,
            crossGridZMod_block_sum_eq_zero hT sgn hθ₁ hω₁ (hblk p₁ h₁ B hv),
            crossGridZMod_block_sum_eq_zero hT sgn hθ₂ hω₂ (hblk p₂ h₂ B hv)])
      (fun e he ↦ sub_eq_zero.mpr <| congrFun hfeq
        ⟨e, Finset.mem_sdiff.mpr ⟨mem_univ e, he⟩⟩) e

/-- Non-maximal (`S ≠ univ`) resonance bound on `fGrid T k₁ ×ˢ fGrid T k₂`:
`Sol.card * T ^ S.card ≤ T ^ (k₁ + k₂)`. -/
theorem card_crossResonantGrid_mul_pow_le_of_ne_univ {k₁ k₂ T : ℕ} (hT : 1 ≤ T)
    (sgn : Fin 2 → Bool)
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    (hind : IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) ν)
    {S : Finset ν.parts} (hSne : S ≠ univ)
    (Sol : Finset ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)))
    (hSol_sub : Sol ⊆ (Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
      (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T))
    (hSol_res : ∀ p ∈ Sol, ∀ B ∈ S,
      ∃ m : ℤ, ∑ e ∈ B.1, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (m : ℝ)) :
    Sol.card * T ^ S.card ≤ T ^ (k₁ + k₂) := by
  have : NeZero T := ⟨by omega⟩
  let C₀ : Finset (Fin 2 ⊕ ν.parts) := (univ \ S).image Sum.inr
  obtain ⟨hcard, hle⟩ := card_crossResonant_frontier_le hT sgn
    (connected_crossIncidenceGraph_univ hind) C₀
    ((sdiff_nonempty.mpr (Finset.ssubset_univ_iff.mpr hSne).not_subset).image Sum.inr)
    Sol hSol_sub fun p hp B hv ↦ hSol_res p hp B
      (by_contra fun hn ↦ hv (mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨mem_univ _, hn⟩)))
  have hC₀ : C₀.card = ν.parts.card - S.card := by
    rw [card_image_of_injective _ Sum.inr_injective, card_sdiff, inter_eq_left.mpr (subset_univ _),
      card_univ, Fintype.card_coe]
  have hS_lt : S.card < ν.parts.card := by
    rw [← Fintype.card_coe ν.parts, ← card_univ]
    exact card_lt_card (Finset.ssubset_univ_iff.mpr hSne)
  have hν_le := card_parts_le_add_one hind
  rw [hC₀] at hcard hle
  exact (Nat.mul_le_mul_right _ hcard).trans_eq (by
    rw [← pow_add]; congr 1; omega)

/-- Maximal (`S = univ`) resonance dichotomy on non-resonant grid pairs:
* if `¬ IsMixedTwoRowPartition ν`, no non-resonant pair can resonate on all blocks (`Sol = ∅`);
* if `IsMixedTwoRowPartition ν`, `Sol.card * T ^ ν.parts.card ≤ T ^ (k₁ + k₂ + 1)`. -/
theorem crossResonantGrid_univ_dichotomy {k₁ k₂ T : ℕ} (hT : 1 ≤ T) (sgn : Fin 2 → Bool)
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    (hind : IsIndecomposablePartition (twoRowFinpartition (Nat.succ_pos k₁) (Nat.succ_pos k₂)) ν)
    (Sol : Finset ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)))
    (hSol_sub : Sol ⊆ (Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
      (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T))
    (hSol_nr : ∀ p ∈ Sol, isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
    (hSol_res : ∀ p ∈ Sol, ∀ B ∈ ν.parts,
      ∃ m : ℤ, ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e = 2 * Real.pi * (m : ℝ)) :
    (¬ IsMixedTwoRowPartition ν → Sol = ∅) ∧
      (IsMixedTwoRowPartition ν → Sol.card * T ^ ν.parts.card ≤ T ^ (k₁ + k₂ + 1)) := by
  refine ⟨fun hnot ↦ eq_empty_of_forall_notMem fun p hp ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨S₀, hS₀, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩ :=
      (isIndecomposablePartition_twoRowFinpartition_iff
        (Nat.succ_pos k₁) (Nat.succ_pos k₂) ν).mp hind
    rw [isMixedTwoRowPartition_def] at hnot; push Not at hnot
    obtain ⟨B, hB, hmiss⟩ := hnot
    by_cases hBc : ∃ c, Sum.inl c ∈ B
    · have hno_inr : ∀ d, Sum.inr d ∉ B := fun d hd ↦ (hmiss hBc) d hd
      let J : Finset (Fin (k₁ + 1)) := univ.filter fun c ↦ Sum.inl c ∈ B
      have hJ_ne : J.Nonempty := let ⟨c, hc⟩ := hBc; ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      have hc₀_not : c₀ ∉ J := fun h ↦ by
        have hEq := ν.eq_of_mem_parts hS₀ hB hc₀ (mem_filter.mp h).2
        exact hno_inr d₀ (hEq ▸ hd₀)
      have hJ_nu : J ≠ univ := fun h ↦ hc₀_not (h ▸ mem_univ _)
      have hsum_eq : ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e =
          (if sgn 0 then (-1 : ℝ) else 1) * ∑ c ∈ J, zeroSumAugment p.1 c := by
        have hB_eq : B = J.map ⟨Sum.inl, Sum.inl_injective⟩ := by
          ext (c | d)
          · simp [J]
          · simp [hno_inr d]
        rw [hB_eq, sum_map, mul_sum]
        exact sum_congr rfl fun c _ ↦ by simp
      obtain ⟨m, hm⟩ := hSol_res p hp B hB
      rw [hsum_eq] at hm
      refine (isNonResonantFreq_iff_forall_proper_zeroSumAugment p.1).mp (hSol_nr p hp).1
        J hJ_ne hJ_nu ?_
      cases hs : sgn 0 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hm
      exacts [⟨m, by linarith⟩, ⟨-m, by push_cast; linarith⟩]
    · push Not at hBc
      obtain ⟨e, heB⟩ := ν.nonempty_of_mem_parts hB
      have hBd : ∃ d, Sum.inr d ∈ B := match e with
        | Sum.inl c => absurd heB (hBc c)
        | Sum.inr d => ⟨d, heB⟩
      let J : Finset (Fin (k₂ + 1)) := univ.filter fun d ↦ Sum.inr d ∈ B
      have hJ_ne : J.Nonempty := let ⟨d, hd⟩ := hBd; ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
      have hd₀_not : d₀ ∉ J := fun h ↦ by
        have hEq := ν.eq_of_mem_parts hS₀ hB hd₀ (mem_filter.mp h).2
        exact hBc c₀ (hEq ▸ hc₀)
      have hJ_nu : J ≠ univ := fun h ↦ hd₀_not (h ▸ mem_univ _)
      have hsum_eq : ∑ e ∈ B, crossSignedFreq sgn p.1 p.2 e =
          (if sgn 1 then (-1 : ℝ) else 1) * ∑ d ∈ J, zeroSumAugment p.2 d := by
        have hB_eq : B = J.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (c | d)
          · simp [hBc c]
          · simp [J]
        rw [hB_eq, sum_map, mul_sum]
        exact sum_congr rfl fun d _ ↦ by simp
      obtain ⟨m, hm⟩ := hSol_res p hp B hB
      rw [hsum_eq] at hm
      refine (isNonResonantFreq_iff_forall_proper_zeroSumAugment p.2).mp (hSol_nr p hp).2
        J hJ_ne hJ_nu ?_
      cases hs : sgn 1 <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at hm
      exacts [⟨m, by linarith⟩, ⟨-m, by push_cast; linarith⟩]
  · have : NeZero T := ⟨by omega⟩
    obtain ⟨hcard, hle⟩ := card_crossResonant_frontier_le hT sgn
      (connected_crossIncidenceGraph_univ hind) {Sum.inl 0} (singleton_nonempty _)
      Sol hSol_sub fun p hp B _ ↦ hSol_res p hp B.1 B.2
    rw [card_singleton] at hcard hle
    have hν_pos : 1 ≤ ν.parts.card := one_le_card.mpr
      (ν.parts_nonempty (nonempty_iff_ne_empty.mp ⟨Sum.inl 0, mem_univ _⟩))
    have hν_le := card_parts_le_add_one hind
    exact (Nat.mul_le_mul_right _ hcard).trans_eq (by
      rw [← pow_add]; congr 1; omega)

/-- For any mixed `2`-row partition `ν`, `1 ≤ ν.parts.card ≤ min (k₁ + 1) (k₂ + 1)` and every
block has cardinality `≥ 2`. -/
theorem card_parts_le_min_of_isMixedTwoRowPartition {k₁ k₂ : ℕ}
    {ν : Finpartition (univ : Finset (Fin (k₁ + 1) ⊕ Fin (k₂ + 1)))}
    (hmix : IsMixedTwoRowPartition ν) :
    1 ≤ ν.parts.card ∧ ν.parts.card ≤ min (k₁ + 1) (k₂ + 1) ∧ ∀ B ∈ ν.parts, 2 ≤ B.card := by
  have h1 : 1 ≤ ν.parts.card := one_le_card.mpr
    (ν.parts_nonempty (nonempty_iff_ne_empty.mp ⟨Sum.inl 0, mem_univ _⟩))
  have hmin1 : ν.parts.card ≤ k₁ + 1 := by
    let f : ν.parts → Fin (k₁ + 1) := fun B ↦ (hmix B.1 B.2).1.choose
    have hf : Function.Injective f := fun B₁ B₂ hEq ↦ Subtype.ext <| by
      have h1 := (hmix B₁.1 B₁.2).1.choose_spec
      have h2 := (hmix B₂.1 B₂.2).1.choose_spec
      have hEq' : (hmix B₁.1 B₁.2).1.choose = (hmix B₂.1 B₂.2).1.choose := hEq
      rw [← hEq'] at h2
      exact ν.eq_of_mem_parts B₁.2 B₂.2 h1 h2
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hmin2 : ν.parts.card ≤ k₂ + 1 := by
    let f : ν.parts → Fin (k₂ + 1) := fun B ↦ (hmix B.1 B.2).2.choose
    have hf : Function.Injective f := fun B₁ B₂ hEq ↦ Subtype.ext <| by
      have h1 := (hmix B₁.1 B₁.2).2.choose_spec
      have h2 := (hmix B₂.1 B₂.2).2.choose_spec
      have hEq' : (hmix B₁.1 B₁.2).2.choose = (hmix B₂.1 B₂.2).2.choose := hEq
      rw [← hEq'] at h2
      exact ν.eq_of_mem_parts B₁.2 B₂.2 h1 h2
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hge2 : ∀ B ∈ ν.parts, 2 ≤ B.card := fun B hB ↦ by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hmix B hB
    exact (card_pair Sum.inl_ne_inr).symm.trans_le
      (card_le_card (insert_subset_iff.mpr ⟨hc, singleton_subset_iff.mpr hd⟩))
  exact ⟨h1, le_min hmin1 hmin2, hge2⟩

private lemma card_filter_isModRowCongruent_fixed_snd {m k₁ k₂ T : ℕ} (hT : 1 ≤ T) (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (ω : Fin k₂ → ℝ) (hω : ω ∈ fGrid T k₂) :
    ((fGrid T k₁).filter fun θ ↦ IsModRowCongruent A B θ ω).card ≤ T ^ (k₁ + 1 - m) := by
  let proj (θ : Fin k₁ → ℝ) (r : Fin (k₁ + 1 - m)) : ℝ := θ ((freeColIso hm hA r).1)
  have hinj : Set.InjOn proj ↑((fGrid T k₁).filter fun θ ↦ IsModRowCongruent A B θ ω) := by
    intro θ₁ h₁ θ₂ h₂ hproj
    obtain ⟨hθ₁G, hcong₁⟩ := mem_filter.mp h₁
    obtain ⟨hθ₂G, hcong₂⟩ := mem_filter.mp h₂
    have hcp : constrainedParams hm hA θ₁ ω = constrainedParams hm hA θ₂ ω := by
      ext idx; refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) idx
      · simp only [constrainedParams_def, Fin.append_left]
        exact congrFun hproj r
      · simp only [constrainedParams_def, Fin.append_right]
    have hinv₁ := (constrainedParams_rightInv hm hA
      (fun j ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ₁G j)).1)
      (fun s ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hω s)).1)
      hcong₁).1
    have hinv₂ := (constrainedParams_rightInv hm hA
      (fun j ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ₂G j)).1)
      (fun s ↦ ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hω s)).1)
      hcong₂).1
    rw [← hinv₁, ← hinv₂, hcp]
  have himg : ((fGrid T k₁).filter fun θ ↦ IsModRowCongruent A B θ ω).image proj ⊆
      fGrid T (k₁ + 1 - m) := fun u hu ↦ by
    obtain ⟨θ, hθ, rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun r ↦
      Fintype.mem_piFinset.mp (mem_filter.mp hθ).1 ((freeColIso hm hA r).1)
  refine (card_image_of_injOn hinj).symm.trans_le ((card_le_card himg).trans_eq ?_)
  simp [Fintype.card_piFinset, card_angularFourierGrid]

private lemma isModRowCongruent_symm {m k₁ k₂ : ℕ}
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    {θ : Fin k₁ → ℝ} {ω : Fin k₂ → ℝ}
    (h : IsModRowCongruent A B θ ω) : IsModRowCongruent B A ω θ := fun i ↦
  let ⟨q, hq⟩ := h i; ⟨-q, by push_cast; linarith⟩

/-- Slice counting bound for congruent Fourier-grid pairs `(θ, ω)` that fail non-resonance:
at most `(2^{k₁} + 2^{k₂}) * T^{k₁ + k₂ - m}` bad pairs (contributing `O(T⁻¹)` error). -/
theorem card_filter_isModRowCongruent_not_nonResonant {m k₁ k₂ T : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hT : 1 ≤ T) (hm : 1 ≤ m)
    {A : Matrix (Fin m) (Fin (k₁ + 1)) ℕ} {B : Matrix (Fin m) (Fin (k₂ + 1)) ℕ}
    (hA : IsBinaryPartitionMatrix A) (hB : IsBinaryPartitionMatrix B) : by
    classical exact
    ((((Fintype.piFinset fun _ : Fin k₁ ↦ angularFourierGrid T) ×ˢ
        (Fintype.piFinset fun _ : Fin k₂ ↦ angularFourierGrid T)).filter fun p ↦
        IsModRowCongruent A B p.1 p.2 ∧ ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)).card) ≤
      (2 ^ k₁ + 2 ^ k₂) * T ^ ((k₁ + 1 - m + k₂) - 1) := by
  classical
  have hm1 : m ≤ k₁ + 1 := le_of_isBinaryPartitionMatrix hA
  have hm2 : m ≤ k₂ + 1 := le_of_isBinaryPartitionMatrix hB
  let bad₁ := ((fGrid T k₁).filter fun θ ↦ ¬ isNonResonantFreq θ).sigma fun θ ↦
    (fGrid T k₂).filter fun ω ↦ IsModRowCongruent B A ω θ
  let bad₂ := ((fGrid T k₂).filter fun ω ↦ ¬ isNonResonantFreq ω).sigma fun ω ↦
    (fGrid T k₁).filter fun θ ↦ IsModRowCongruent A B θ ω
  let Sol := (fGrid T k₁ ×ˢ fGrid T k₂).filter fun p ↦
    IsModRowCongruent A B p.1 p.2 ∧ ¬(isNonResonantFreq p.1 ∧ isNonResonantFreq p.2)
  have hsub : Sol.card ≤ bad₁.card + bad₂.card := by
    let S₁ := Sol.filter fun p ↦ ¬ isNonResonantFreq p.1
    let S₂ := Sol.filter fun p ↦ ¬ isNonResonantFreq p.2
    have hS_sub : Sol ⊆ S₁ ∪ S₂ := fun p hp ↦ by
      rcases not_and_or.mp (mem_filter.mp hp).2.2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩)
    have h1 : S₁.card ≤ bad₁.card := Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ by
        obtain ⟨hpS, hn₁⟩ := mem_filter.mp hp
        obtain ⟨hpG, hcong, _⟩ := mem_filter.mp hpS
        obtain ⟨hθG, hωG⟩ := mem_product.mp hpG
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hθG, hn₁⟩,
          mem_filter.mpr ⟨hωG, isModRowCongruent_symm hcong⟩⟩)
      (fun p₁ _ p₂ _ hEq ↦ by
        have hfst := congrArg Sigma.fst hEq
        have hsnd := eq_of_heq (Sigma.ext_iff.mp hEq).2
        exact Prod.ext hfst hsnd)
    have h2 : S₂.card ≤ bad₂.card := Finset.card_le_card_of_injOn (fun p ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by
        obtain ⟨hpS, hn₂⟩ := mem_filter.mp hp
        obtain ⟨hpG, hcong, _⟩ := mem_filter.mp hpS
        obtain ⟨hθG, hωG⟩ := mem_product.mp hpG
        exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hωG, hn₂⟩, mem_filter.mpr ⟨hθG, hcong⟩⟩)
      (fun p₁ _ p₂ _ hEq ↦ by
        have hfst := congrArg Sigma.fst hEq
        have hsnd := eq_of_heq (Sigma.ext_iff.mp hEq).2
        exact Prod.ext hsnd hfst)
    exact ((card_le_card hS_sub).trans (card_union_le S₁ S₂)).trans (Nat.add_le_add h1 h2)
  have hb₁ : bad₁.card ≤ 2 ^ k₁ * T ^ ((k₁ + 1 - m + k₂) - 1) := by
    rw [card_sigma]
    have hrow : ∀ θ ∈ (fGrid T k₁).filter (fun θ ↦ ¬ isNonResonantFreq θ),
        ((fGrid T k₂).filter fun ω ↦ IsModRowCongruent B A ω θ).card ≤ T ^ (k₂ + 1 - m) :=
      fun θ hθ ↦ card_filter_isModRowCongruent_fixed_snd hT hm hB θ (mem_filter.mp hθ).1
    refine ((sum_le_sum hrow).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans ?_
    have hc₁ := (card_filter_not_isNonResonantFreq_le hT).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le (2 ^ k₁) 1))
    refine (Nat.mul_le_mul_right _ hc₁).trans_eq ?_
    rw [Nat.mul_assoc, ← pow_add]
    congr 2; omega
  have hb₂ : bad₂.card ≤ 2 ^ k₂ * T ^ ((k₁ + 1 - m + k₂) - 1) := by
    rw [card_sigma]
    have hrow : ∀ ω ∈ (fGrid T k₂).filter (fun ω ↦ ¬ isNonResonantFreq ω),
        ((fGrid T k₁).filter fun θ ↦ IsModRowCongruent A B θ ω).card ≤ T ^ (k₁ + 1 - m) :=
      fun ω hω ↦ card_filter_isModRowCongruent_fixed_snd hT hm hA ω (mem_filter.mp hω).1
    refine ((sum_le_sum hrow).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans ?_
    have hc₂ := (card_filter_not_isNonResonantFreq_le hT).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le (2 ^ k₂) 1))
    refine (Nat.mul_le_mul_right _ hc₂).trans_eq ?_
    rw [Nat.mul_assoc, ← pow_add]
    congr 2; omega
  exact (hsub.trans (Nat.add_le_add hb₁ hb₂)).trans_eq (by ring)

end CrossOrderIncidenceRank

end Papers.arxiv_2410_15187
