module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.ProbabilityCouplings

/-!
# Competing 1D Long-Range Growth: Boxes, Deterministic Protection & Erratum

Formalizes the deterministic and box-independence prerequisites for `thm:1d long-range`
(`main.tex`, lines 276-282, 1091-1145):

1. **Box predicates, disjointness, and independence (`OneDimBoxes`)**:
   `oneDimTopBox`, `oneDimBotBox`, `oneDimBoxSuccessBool`, `iIndepSet_oneDimBoxSuccessBool`,
   and `indep_axis_blockSigma_offAxis`.
2. **Deterministic protection (`OneDimDeterministicProtection`)**:
   `oneDimLongRange_eventuallyBlue_of_safe` proves `(0, 0)` is eventually blue from a finite
   covering family of safe gap rectangles between successful boxes and a blue seed on `[0, M₀]`.
3. **Counterexample to `main.tex` line 1093 (`OneDimErratum`)**:
   `oneDimLongRange_erratum_tau_div_insufficient` exhibits `ρ = 1`, `τ = 3`, `r = 1`, `M₀ = 8`
   with no `3` consecutive red sites ever on `ℤ × {0}` yet `stateAt ... 3 (0, 0) = .red`.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 276-282; Section 4,
lines 1091-1145), generalized from `r = 1` to arbitrary `r > 0`.

## Formalization Notes

In `main.tex` line 1093, the text asks that no `τ` consecutive red points reach
`[0, δ / p] × {0}` by time `δ / (τ p)`. With `ρ = 1, τ = 3, r = 1, M_0 = 8`
(`oneDimLongRange_erratum_tau_div_insufficient`), no `3` consecutive sites on the
`x`-axis are ever red, yet `(0, 0)` turns red at `t = 3 > 8 / 3`. Ruling out `τ` consecutive
initial red columns in each gap rectangle `[k₁ N, (k₂ + 1) N - 1] × [-H, H]` yields
`oneDimLongRange_eventuallyBlue_of_safe`.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

section OneDimBoxes

private abbrev bSigma (S : Set (ℤ × ℤ)) : MeasurableSpace (ℤ × ℤ → Bool) :=
  TauCeti.Probability.blockSigma (fun z (β : ℤ × ℤ → Bool) ↦ β z) S
private abbrev offAxisSigma := bSigma {z : ℤ × ℤ | z.2 ≠ 0}
private abbrev axisSigma := bSigma {z : ℤ × ℤ | z.2 = 0}
private lemma offAxis_le {s : Set (ℤ × ℤ → Bool)} (hs : MeasurableSet[offAxisSigma] s) :
    MeasurableSet s := TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _ hs
private lemma axis_le {s : Set (ℤ × ℤ → Bool)} (hs : MeasurableSet[axisSigma] s) :
    MeasurableSet s := TauCeti.Probability.blockSigma_le _ (fun _ _ ↦ measurable_pi_apply _) _ hs
private lemma measurable_of_offAxis {α : Type*} [MeasurableSpace α]
    {f : (ℤ × ℤ → Bool) → α} (hf : Measurable[offAxisSigma] f) : Measurable f :=
  fun _ ht ↦ offAxis_le (hf ht)
private lemma measurableSet_coord_true {S : Set (ℤ × ℤ)} {z : ℤ × ℤ} (hz : z ∈ S) :
    MeasurableSet[bSigma S] ((fun β : ℤ × ℤ → Bool ↦ β z) ⁻¹' {true}) :=
  (measurableSet_singleton true).preimage
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun w (β : ℤ × ℤ → Bool) ↦ β w) hz)

/-- Top `N × N` protection box `[k * N, (k + 1) * N - 1] × [1, N]` in `ℤ × ℤ`. -/
def oneDimTopBox (N : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  rectBox (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1) 1 (N : ℤ)

lemma oneDimTopBox_def (N : ℕ) (k : ℤ) :
    oneDimTopBox N k = rectBox (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1) 1 (N : ℤ) := by rfl

@[simp, grind =] lemma mem_oneDimTopBox_iff {N : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ oneDimTopBox N k ↔
      k * (N : ℤ) ≤ z.1 ∧ z.1 ≤ (k + 1) * (N : ℤ) - 1 ∧ 1 ≤ z.2 ∧ z.2 ≤ (N : ℤ) := by
  rw [oneDimTopBox_def, mem_rectBox_iff]

/-- Bottom `N × N` protection box `[k * N, (k + 1) * N - 1] × [-N, -1]` in `ℤ × ℤ`. -/
def oneDimBotBox (N : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  rectBox (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1) (-(N : ℤ)) (-1)

lemma oneDimBotBox_def (N : ℕ) (k : ℤ) :
    oneDimBotBox N k = rectBox (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1) (-(N : ℤ)) (-1) := by rfl

@[simp, grind =] lemma mem_oneDimBotBox_iff {N : ℕ} {k : ℤ} {z : ℤ × ℤ} :
    z ∈ oneDimBotBox N k ↔
      k * (N : ℤ) ≤ z.1 ∧ z.1 ≤ (k + 1) * (N : ℤ) - 1 ∧ -(N : ℤ) ≤ z.2 ∧ z.2 ≤ -1 := by
  rw [oneDimBotBox_def, mem_rectBox_iff]

/-- Box `k` is successful for `(N, ρ)` in `βB` if both `oneDimTopBox N k` and `oneDimBotBox N k`
contain `ρ` consecutive rows each having at least one `true` site in `[k * N, (k + 1) * N - 1]`.
-/
def oneDimBoxSuccessBool (N ρ : ℕ) (k : ℤ) (βB : ℤ × ℤ → Bool) : Prop :=
  (∃ y₀ : ℤ, 1 ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ (N : ℤ) ∧ ∀ i ∈ Finset.range ρ,
      ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), βB (x, y₀ + (i : ℤ)) = true) ∧
  (∃ y₀ : ℤ, -(N : ℤ) ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ -1 ∧ ∀ i ∈ Finset.range ρ,
      ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), βB (x, y₀ + (i : ℤ)) = true)

lemma oneDimBoxSuccessBool_def (N ρ : ℕ) (k : ℤ) (βB : ℤ × ℤ → Bool) :
    oneDimBoxSuccessBool N ρ k βB =
      ((∃ y₀ : ℤ, 1 ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ (N : ℤ) ∧ ∀ i ∈ Finset.range ρ,
          ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
            βB (x, y₀ + (i : ℤ)) = true) ∧
       (∃ y₀ : ℤ, -(N : ℤ) ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ -1 ∧ ∀ i ∈ Finset.range ρ,
          ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
            βB (x, y₀ + (i : ℤ)) = true)) := by rfl

@[simp, grind =] lemma oneDimBoxSuccessBool_iff (N ρ : ℕ) (k : ℤ) (βB : ℤ × ℤ → Bool) :
    oneDimBoxSuccessBool N ρ k βB ↔
      (∃ y₀ : ℤ, 1 ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ (N : ℤ) ∧ ∀ i ∈ Finset.range ρ,
          ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
            βB (x, y₀ + (i : ℤ)) = true) ∧
      (∃ y₀ : ℤ, -(N : ℤ) ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ -1 ∧ ∀ i ∈ Finset.range ρ,
          ∃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
            βB (x, y₀ + (i : ℤ)) = true) := by exact Iff.rfl

lemma disjoint_oneDimTopBox_oneDimBotBox (N : ℕ) (k₁ k₂ : ℤ) :
    Disjoint (oneDimTopBox N k₁ : Set (ℤ × ℤ)) (oneDimBotBox N k₂ : Set (ℤ × ℤ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_coe, mem_oneDimTopBox_iff, mem_oneDimBotBox_iff] at h1 h2; omega

lemma disjoint_oneDimBoxPair_of_ne {N : ℕ} {k₁ k₂ : ℤ} (h : k₁ ≠ k₂) :
    Disjoint ((oneDimTopBox N k₁ ∪ oneDimBotBox N k₁ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
      ((oneDimTopBox N k₂ ∪ oneDimBotBox N k₂ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
  Set.disjoint_left.mpr fun z h1 h2 ↦ by
    have hx : ∀ {k : ℤ}, z ∈ (oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) →
        k * (N : ℤ) ≤ z.1 ∧ z.1 ≤ (k + 1) * (N : ℤ) - 1 := fun hk ↦ by
      simp only [Finset.mem_union, mem_oneDimTopBox_iff, mem_oneDimBotBox_iff] at hk
      rcases hk with hk | hk <;> exact ⟨hk.1, hk.2.1⟩
    have := hx (Finset.mem_coe.mp h1); have := hx (Finset.mem_coe.mp h2)
    have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    rcases lt_or_gt_of_ne h with hlt | hlt <;> nlinarith

lemma oneDimBoxPair_disjoint_axis (N : ℕ) (k : ℤ) :
    Disjoint ((oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
      {z : ℤ × ℤ | z.2 = 0} :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_coe, Finset.mem_union, mem_oneDimTopBox_iff, mem_oneDimBotBox_iff,
      Set.mem_ofPred_eq] at h1 h2; rcases h1 with h1 | h1 <;> omega

lemma oneDimBoxPair_subset_offAxis (N : ℕ) (k : ℤ) :
    ((oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆
      {z : ℤ × ℤ | z.2 ≠ 0} :=
  fun _ hz ↦ Set.disjoint_left.mp (oneDimBoxPair_disjoint_axis N k) hz

lemma measurableSet_blockSigma_oneDimBoxSuccessBool (N ρ : ℕ) (k : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun z (βB : ℤ × ℤ → Bool) ↦ βB z)
        ((oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))]
      {βB : ℤ × ℤ → Bool | oneDimBoxSuccessBool N ρ k βB} := by
  let S : Set (ℤ × ℤ) :=
    ((oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))
  let boxEv : ℤ → ℤ → Set (ℤ × ℤ → Bool) := fun yLo yHi ↦
    ⋃ y₀ ∈ Finset.Icc yLo yHi, ⋂ i ∈ Finset.range ρ,
      ⋃ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1),
        (fun βB : ℤ × ℤ → Bool ↦ βB (x, y₀ + (i : ℤ))) ⁻¹' {true}
  have hm (yLo yHi : ℤ) (hsub : ∀ y₀ ∈ Finset.Icc yLo yHi, ∀ i ∈ Finset.range ρ,
      ∀ x ∈ Finset.Icc (k * (N : ℤ)) ((k + 1) * (N : ℤ) - 1), (x, y₀ + (i : ℤ)) ∈ S) :
      MeasurableSet[bSigma S] (boxEv yLo yHi) :=
    @Finset.measurableSet_biUnion _ _ (bSigma S) _ _ fun y₀ hy₀ ↦
      @Finset.measurableSet_biInter _ _ (bSigma S) _ _ fun i hi ↦
        @Finset.measurableSet_biUnion _ _ (bSigma S) _ _ fun x hx ↦
          measurableSet_coord_true (hsub y₀ hy₀ i hi x hx)
  rw [show {βB : ℤ × ℤ → Bool | oneDimBoxSuccessBool N ρ k βB} =
      boxEv 1 ((N : ℤ) - (ρ : ℤ) + 1) ∩ boxEv (-(N : ℤ)) (-(ρ : ℤ)) by
    ext βB; simp only [oneDimBoxSuccessBool_def, boxEv, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_Icc,
      Finset.mem_range, exists_prop]
    exact and_congr
      ⟨fun ⟨y₀, h1, _, h⟩ ↦ ⟨y₀, ⟨h1, by omega⟩, h⟩, fun ⟨y₀, ⟨h1, _⟩, h⟩ ↦ ⟨y₀, h1, by omega, h⟩⟩
      ⟨fun ⟨y₀, h1, _, h⟩ ↦ ⟨y₀, ⟨h1, by omega⟩, h⟩,
        fun ⟨y₀, ⟨h1, _⟩, h⟩ ↦ ⟨y₀, h1, by omega, h⟩⟩]
  refine (hm _ _ fun y₀ hy₀ i hi x hx ↦ ?_).inter (hm _ _ fun y₀ hy₀ i hi x hx ↦ ?_) <;>
    (rw [Finset.mem_Icc] at hy₀ hx; rw [Finset.mem_range] at hi; rw [Finset.mem_coe])
  · exact Finset.mem_union_left _ (mem_oneDimTopBox_iff.mpr ⟨hx.1, hx.2, by omega, by omega⟩)
  · exact Finset.mem_union_right _ (mem_oneDimBotBox_iff.mpr ⟨hx.1, hx.2, by omega, by omega⟩)

lemma measurableSet_oneDimBoxSuccessBool (N ρ : ℕ) (k : ℤ) :
    MeasurableSet {βB : ℤ × ℤ → Bool | oneDimBoxSuccessBool N ρ k βB} :=
  offAxis_le (TauCeti.Probability.blockSigma_mono (oneDimBoxPair_subset_offAxis N k) _
    (measurableSet_blockSigma_oneDimBoxSuccessBool N ρ k))

theorem iIndepSet_oneDimBoxSuccessBool (N ρ : ℕ) (θ : unitInterval) :
    iIndepSet (fun k : ℤ ↦ {βB : ℤ × ℤ → Bool | oneDimBoxSuccessBool N ρ k βB})
      (bernoulliHomMeasure (ℤ × ℤ) θ) :=
  bernoulliHomMeasure_iIndepSet_of_disjoint θ
    (fun k : ℤ ↦ ((oneDimTopBox N k ∪ oneDimBotBox N k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
    (fun _ _ h ↦ disjoint_oneDimBoxPair_of_ne h)
    (fun k ↦ {βB : ℤ × ℤ → Bool | oneDimBoxSuccessBool N ρ k βB})
    (fun k ↦ measurableSet_blockSigma_oneDimBoxSuccessBool N ρ k)

theorem indep_axis_blockSigma_offAxis (θ : unitInterval) :
    Indep (TauCeti.Probability.blockSigma (fun z (βB : ℤ × ℤ → Bool) ↦ βB z)
        {z : ℤ × ℤ | z.2 = 0})
      (TauCeti.Probability.blockSigma (fun z (βB : ℤ × ℤ → Bool) ↦ βB z)
        {z : ℤ × ℤ | z.2 ≠ 0})
      (bernoulliHomMeasure (ℤ × ℤ) θ) :=
  TauCeti.Probability.indep_blockSigma_of_disjoint
    (by rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ θ))
    (fun z ↦ measurable_pi_apply z) (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)

end OneDimBoxes

section OneDimDeterministicProtection

private noncomputable def gapHeight (ρ N : ℕ) (r : ℝ) (g : ℤ × ℤ) : ℤ :=
  ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℤ) * ((g.2 - g.1).toNat + 1 : ℤ) * (N : ℤ)
private lemma N_le_gapHeight {ρ N : ℕ} (r : ℝ) (g : ℤ × ℤ) : (N : ℤ) ≤ gapHeight ρ N r g := by
  have h1 : (1 : ℤ) ≤ ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℤ) * ((g.2 - g.1).toNat + 1 : ℤ) := by
    push_cast
    nlinarith [Int.natCast_nonneg ⌈(ρ : ℝ) / r⌉₊, show (1 : ℤ) ≤ (g.2 - g.1).toNat + 1 by omega]
  dsimp only [gapHeight]; nlinarith
private lemma isChain_abs_proj_le (f : ℤ × ℤ → ℤ) (B : ℕ) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []), γ.IsChain (fun a b ↦ |f a - f b| ≤ (B : ℤ)) →
      |f (γ.head hγ) - f (γ.getLast hγ)| ≤ ((γ.length - 1 : ℕ) : ℤ) * (B : ℤ)
  | [], hγ, _ => absurd rfl hγ
  | [_], _, _ => by simp
  | a :: b :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    have ih := isChain_abs_proj_le f B (b :: rest) (List.cons_ne_nil b rest) hch.2
    have htri := abs_sub_le (f a) (f b) (f ((b :: rest).getLast (List.cons_ne_nil b rest)))
    have hcast : (((a :: b :: rest).length - 1 : ℕ) : ℤ) * B =
        (((b :: rest).length - 1 : ℕ) : ℤ) * B + B := by
      rw [show (a :: b :: rest).length - 1 = (b :: rest).length - 1 + 1 by simp]; push_cast; ring
    rw [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest), hcast]
    rw [List.head_cons] at ih; linarith [hch.1, htri]
private lemma isChain_proj_eq (f : ℤ × ℤ → ℤ) : ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
    γ.IsChain (fun a b ↦ f a = f b) → ∀ z ∈ γ, f z = f (γ.getLast hγ)
  | [], hγ, _, _, _ => absurd rfl hγ
  | [_], _, _, z, hz => by rw [List.mem_singleton] at hz; subst hz; simp
  | _ :: b :: rest, _, hch, z, hz => by
    rw [List.isChain_cons_cons] at hch
    have ih := isChain_proj_eq f (b :: rest) (List.cons_ne_nil b rest) hch.2
    rw [List.getLast_cons (List.cons_ne_nil b rest)]
    exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hch.1.trans (ih b List.mem_cons_self)) (ih z)
private lemma isChain_vertNbhd_bounds {ρ : ℕ} {γ : List (ℤ × ℤ)} (hγ : γ ≠ [])
    (hch : γ.IsChain (fun a b ↦ a - b ∈ vertNbhd ρ)) :
    (∀ z ∈ γ, z.1 = (γ.getLast hγ).1) ∧
      |(γ.head hγ).2 - (γ.getLast hγ).2| ≤ ((γ.length - 1 : ℕ) : ℤ) * (ρ : ℤ) :=
  ⟨isChain_proj_eq Prod.fst γ hγ (hch.imp fun _ _ h ↦ sub_eq_zero.mp (mem_vertNbhd_iff.mp h).1),
    isChain_abs_proj_le Prod.snd ρ γ hγ
      (hch.imp fun _ _ h ↦ abs_le.mpr (mem_vertNbhd_iff.mp h).2)⟩
private lemma isChain_horizNbhd_bounds {τ : ℕ} {γ : List (ℤ × ℤ)} (hγ : γ ≠ [])
    (hch : γ.IsChain (fun a b ↦ a - b ∈ horizNbhd τ)) :
    (∀ z ∈ γ, z.2 = (γ.getLast hγ).2) ∧
      |(γ.head hγ).1 - (γ.getLast hγ).1| ≤ ((γ.length - 1 : ℕ) : ℤ) * (τ : ℤ) :=
  ⟨isChain_proj_eq Prod.snd γ hγ
      (hch.imp fun _ _ h ↦ sub_eq_zero.mp (mem_horizNbhd_iff.mp h).2.2),
    isChain_abs_proj_le Prod.fst τ γ hγ (hch.imp fun _ _ h ↦ by
      have := mem_horizNbhd_iff.mp h; exact abs_le.mpr ⟨this.1, this.2.1⟩)⟩
private lemma column_red_cone_bound {ρ τ : ℕ} {r : ℝ} (hr : 0 < r) {ω : ℤ × ℤ → SiteColor}
    (coin : ℤ × ℤ → Bool) {x y H : ℤ} {t : ℝ} (ht : 0 ≤ t)
    (hH : |y| + (⌊t / r⌋₊ : ℤ) * (ρ : ℤ) ≤ H)
    (hsafe : ∀ y' ∈ Finset.Icc (-H) H, ω (x, y') ≠ .red) :
    stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin t (x, y) ≠ .red := fun hred ↦ by
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _⟩ := exists_red_chain_of_stateAt_eq_red hr ht hred
  obtain ⟨hx_col, hy2⟩ := isChain_vertNbhd_bounds hγ hch; rw [hlast] at hy2
  have hlen_le : ((γ.length - 1 : ℕ) : ℤ) * ρ ≤ (⌊t / r⌋₊ : ℤ) * ρ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (Int.natCast_nonneg ρ)
  have htri : |(γ.head hγ).2| ≤ |(γ.head hγ).2 - y| + |y| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_sub_le (γ.head hγ).2 y 0
  exact hsafe (γ.head hγ).2 (Finset.mem_Icc.mpr (abs_le.mp (by linarith [abs_le.mp hy2])))
    ((Prod.ext (by rw [hx_col _ (List.head_mem hγ), hlast]) rfl :
      γ.head hγ = (x, (γ.head hγ).2)) ▸ hhead)
private lemma isChain_discrete_ivt (a b : ℤ) (hab : a ≤ b) :
    ∀ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []), γ.IsChain (fun u v ↦ |u.2 - v.2| ≤ b - a + 1) →
      (((γ.head hγ).2 > b ∧ (γ.getLast hγ).2 < a) ∨
        ((γ.head hγ).2 < a ∧ (γ.getLast hγ).2 > b)) → ∃ z ∈ γ, a ≤ z.2 ∧ z.2 ≤ b
  | [], hγ, _, _ => absurd rfl hγ
  | [_], _, _, h => by simp only [List.head_singleton, List.getLast_singleton] at h; omega
  | x :: y :: rest, _, hch, h => by
    rw [List.isChain_cons_cons] at hch; have hstep := abs_le.mp hch.1
    by_cases hy : a ≤ y.2 ∧ y.2 ≤ b
    · exact ⟨y, List.mem_cons_of_mem x List.mem_cons_self, hy⟩
    · rw [List.head_cons, List.getLast_cons (List.cons_ne_nil y rest)] at h
      obtain ⟨z, hz, hza, hzb⟩ := isChain_discrete_ivt a b hab (y :: rest)
        (List.cons_ne_nil y rest) hch.2
        (by rw [List.head_cons]; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega)
      exact ⟨z, List.mem_cons_of_mem x hz, hza, hzb⟩
private lemma gap_height_bound {ρ N : ℕ} {r : ℝ} (hr : 0 < r) (hρN : ρ ≤ N)
    {k₁ k₂ : ℤ} (hk : k₁ < k₂) {y : ℤ} (hy : |y| ≤ (N : ℤ)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ ((((k₂ - k₁).toNat + 1) * N : ℕ) : ℝ)) {yv : ℤ × ℤ} (hyv : yv ∈ vertNbhd ρ) :
    |(y + yv.2)| + (⌊s / r⌋₊ : ℤ) * (ρ : ℤ) ≤ gapHeight ρ N r (k₁, k₂) := by
  let ℓ : ℕ := (k₂ - k₁).toNat; have hyv_m := mem_vertNbhd_iff.mp hyv
  have h2N : |y + yv.2| ≤ ((ℓ + 1 : ℕ) : ℤ) * N := by
    nlinarith [abs_add_le y yv.2, abs_le.mpr ⟨hyv_m.2.1, hyv_m.2.2⟩,
      show (ρ : ℤ) ≤ N by exact_mod_cast hρN, show (2 : ℤ) ≤ ((ℓ + 1 : ℕ) : ℤ) by omega]
  have hfl_real : (⌊s / r⌋₊ : ℝ) * ρ ≤ (⌈(ρ : ℝ) / r⌉₊ : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * N :=
    (mul_le_mul_of_nonneg_right ((Nat.floor_le (div_nonneg hs0 hr.le)).trans
      (div_le_div_of_nonneg_right hsT hr.le)) (by positivity)).trans (by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans_eq
        (by push_cast; ring))
  have hfl_int : (⌊s / r⌋₊ : ℤ) * ρ ≤ (⌈(ρ : ℝ) / r⌉₊ : ℤ) * ((ℓ + 1 : ℕ) : ℤ) * N := by
    exact_mod_cast (by exact_mod_cast hfl_real : ⌊s / r⌋₊ * ρ ≤ ⌈(ρ : ℝ) / r⌉₊ * (ℓ + 1) * N)
  push_cast at h2N hfl_int
  linarith [show (0 : ℤ) ≤ ((ℓ : ℤ) + 1) * N by positivity,
    show gapHeight ρ N r (k₁, k₂) = ((⌈(ρ : ℝ) / r⌉₊ : ℤ) + 2) * (((ℓ : ℤ) + 1) * N) by
      dsimp only [gapHeight, ℓ]; push_cast; ring]
private lemma gap_fill_row {ρ τ N : ℕ} (hτ : 1 ≤ τ) {r : ℝ} (hr : 0 < r) (hρN : ρ ≤ N)
    {k₁ k₂ : ℤ} (hk : k₁ < k₂) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    {y xStart : ℤ} (hy : |y| ≤ (N : ℤ))
    (hxStart : xStart ∈ Finset.Icc (k₁ * (N : ℤ)) ((k₂ + 1) * (N : ℤ) - 1))
    (hblueStart : ω (xStart, y) = .blue)
    (hnoTauRed : ∀ x₀ : ℤ, k₁ * (N : ℤ) ≤ x₀ → x₀ + (τ : ℤ) - 1 ≤ (k₂ + 1) * (N : ℤ) - 1 →
      ∃ j ∈ Finset.range τ, ∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂))
        (gapHeight ρ N r (k₁, k₂)), ω (x₀ + (j : ℤ), y') ≠ .red) :
    let T_fill : ℕ := ((k₂ - k₁).toNat + 1) * N
    ∀ x ∈ Finset.Icc (k₁ * (N : ℤ)) ((k₂ + 1) * (N : ℤ) - 1),
      (∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂)) (gapHeight ρ N r (k₁, k₂)),
        ω (x, y') ≠ .red) →
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (T_fill : ℝ) (x, y) = .blue := by
  intro T_fill x hx hxsafe
  have hT_width : (k₂ + 1) * (N : ℤ) - 1 - k₁ * N + 1 = (T_fill : ℤ) := by
    have : k₂ = k₁ + ((k₂ - k₁).toNat : ℤ) := by omega
    rw [this]; dsimp only [T_fill]; push_cast; ring
  have hxStart_m := Finset.mem_Icc.mp hxStart; have hx_m := Finset.mem_Icc.mp hx
  have hN_le_H := N_le_gapHeight (ρ := ρ) (N := N) r (k₁, k₂)
  have hstep_blue : ∀ {x₁ x₂ : ℤ} {d₁ d₂ : ℕ}, d₁ < d₂ → d₂ ≤ T_fill → |x₁ - x₂| ≤ (τ : ℤ) →
      (∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂)) (gapHeight ρ N r (k₁, k₂)),
        ω (x₁, y') ≠ .red) →
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (d₁ : ℝ) (x₂, y) = .blue →
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (d₂ : ℝ) (x₁, y) = .blue :=
    fun {x₁ x₂ d₁ d₂} hd12 hd2T hxd h1safe h2blue ↦ by
      have hm := abs_le.mp hxd; have hy_a := abs_le.mp hy
      refine stateAt_eq_blue_of_no_red_step hr (by omega : 1 ≤ d₂) (by exact_mod_cast hd12) le_rfl
        (b := (x₂ - x₁, 0)) (by rw [mem_horizNbhd_iff]; exact ⟨by omega, by omega, rfl⟩)
        ((show (x₁, y) + (x₂ - x₁, 0) = (x₂, y) by ext <;> simp) ▸ h2blue)
        (h1safe y (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)) fun yv hyv s' hs0 hs' ↦ ?_
      rw [show (x₁, y) + yv = (x₁, y + yv.2) by ext <;> simp [(mem_vertNbhd_iff.mp hyv).1]]
      exact column_red_cone_bound (τ := τ) hr coin hs0
        (gap_height_bound hr hρN hk hy hs0 (le_trans hs'.le (by exact_mod_cast hd2T)) hyv) h1safe
  have hind : ∀ d : ℕ, ∀ x' : ℤ, (x' - xStart).natAbs = d →
      k₁ * (N : ℤ) ≤ x' → x' ≤ (k₂ + 1) * (N : ℤ) - 1 →
      (∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂)) (gapHeight ρ N r (k₁, k₂)),
        ω (x', y') ≠ .red) →
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (d : ℝ) (x', y) = .blue := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro x' hxeq hx'L hx'R hx'safe
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simpa [show x' = xStart by omega, stateAt_zero] using hblueStart
      · have hd_T : d ≤ T_fill := by omega
        by_cases hd_tau : d ≤ τ
        · exact hstep_blue (x₁ := x') (x₂ := xStart) hd_pos hd_T (by rw [abs_le]; omega) hx'safe
            (by simpa [stateAt_zero] using hblueStart)
        · let x₀ : ℤ := if xStart < x' then x' - (τ : ℤ) else x' + 1
          obtain ⟨j, hj, hjsafe⟩ := hnoTauRed x₀ (by dsimp only [x₀]; split_ifs <;> omega)
            (by dsimp only [x₀]; split_ifs <;> omega)
          rw [Finset.mem_range] at hj
          let x'' : ℤ := x₀ + (j : ℤ); let d'' : ℕ := (x'' - xStart).natAbs
          have hd''_lt : d'' < d := by dsimp only [d'', x'', x₀]; split_ifs <;> omega
          exact hstep_blue hd''_lt hd_T
            (by dsimp only [x'', x₀]; rw [abs_le]; split_ifs <;> omega) hx'safe
            (ih d'' hd''_lt x'' rfl (by dsimp only [x'', x₀]; split_ifs <;> omega)
              (by dsimp only [x'', x₀]; split_ifs <;> omega) hjsafe)
  have hb := hind (x - xStart).natAbs x rfl hx_m.1 hx_m.2 hxsafe
  rw [stateAt_mono_time hr (t₁ := ((x - xStart).natAbs : ℝ))
    (by exact_mod_cast show (x - xStart).natAbs ≤ T_fill by omega) (by rw [hb]; decide), hb]
private lemma single_gap_safe_col_never_red {ρ τ N : ℕ} (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ) {r : ℝ}
    (hr : 0 < r) {k₁ k₂ : ℤ} (hk : k₁ < k₂) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hsuc : oneDimBoxSuccessBool N ρ k₁ (fun z ↦ decide (ω z = .blue)))
    (hnoTauRed : ∀ x₀ : ℤ, k₁ * (N : ℤ) ≤ x₀ → x₀ + (τ : ℤ) - 1 ≤ (k₂ + 1) * (N : ℤ) - 1 →
      ∃ j ∈ Finset.range τ, ∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂))
        (gapHeight ρ N r (k₁, k₂)), ω (x₀ + (j : ℤ), y') ≠ .red) :
    ∀ x ∈ Finset.Icc (k₁ * (N : ℤ)) ((k₂ + 1) * (N : ℤ) - 1),
      (∀ y' ∈ Finset.Icc (-gapHeight ρ N r (k₁, k₂)) (gapHeight ρ N r (k₁, k₂)),
        ω (x, y') ≠ .red) →
      ∀ y ∈ Finset.Icc (-(ρ : ℤ)) (ρ : ℤ),
      ∀ t : ℝ, stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin t (x, y) ≠ .red := by
  intro x hx hxsafe y hy t hred; have hy_m := Finset.mem_Icc.mp hy
  obtain ⟨yT, _, hyT2, hrowT⟩ := hsuc.1; obtain ⟨yB, hyB1, _, hrowB⟩ := hsuc.2
  have hρN : ρ ≤ N := by omega
  have hH_ge_N := N_le_gapHeight (ρ := ρ) (N := N) r (k₁, k₂)
  rcases le_or_gt t 0 with ht0 | ht_pos
  · rw [stateAt_of_nonpos _ _ hr _ _ ht0] at hred
    exact hxsafe y (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hred
  let T_fill : ℕ := ((k₂ - k₁).toNat + 1) * N
  have hfill : ∀ {y₀ : ℤ}, -(N : ℤ) ≤ y₀ → y₀ + (ρ : ℤ) - 1 ≤ (N : ℤ) →
      (∀ i ∈ Finset.range ρ, ∃ xS ∈ Finset.Icc (k₁ * (N : ℤ)) ((k₁ + 1) * (N : ℤ) - 1),
        decide (ω (xS, y₀ + (i : ℤ)) = .blue) = true) →
      ∀ i ∈ Finset.range ρ,
        stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (T_fill : ℝ) (x, y₀ + (i : ℤ)) = .blue := by
    intro y₀ _ _ hrow i hi; obtain ⟨xS, hxS, hbx⟩ := hrow i hi
    rw [Finset.mem_Icc] at hxS; rw [Finset.mem_range] at hi
    have hk_le : (k₁ + 1) * (N : ℤ) - 1 ≤ (k₂ + 1) * (N : ℤ) - 1 := by
      nlinarith [show k₁ + 1 ≤ k₂ + 1 by omega]
    exact gap_fill_row hτ hr hρN hk coin (by rw [abs_le]; omega)
      (Finset.mem_Icc.mpr ⟨hxS.1, by omega⟩) (of_decide_eq_true hbx) hnoTauRed x hx hxsafe
  have htop_blue := hfill (by omega) hyT2 hrowT; have hbot_blue := hfill hyB1 (by omega) hrowB
  have hno_in : ∀ {y₀ : ℤ}, (∀ i ∈ Finset.range ρ,
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (T_fill : ℝ) (x, y₀ + (i : ℤ)) = .blue) →
      ¬ (y₀ ≤ y ∧ y ≤ y₀ + (ρ : ℤ) - 1) := fun {y₀} hbl ⟨h1, h2⟩ ↦ by
    have hb := hbl (y - y₀).toNat (Finset.mem_range.mpr (by omega))
    rw [show y₀ + ((y - y₀).toNat : ℤ) = y by omega] at hb
    exact not_eventuallyBlue_and_eventuallyRed hr
      ⟨⟨T_fill, Nat.cast_nonneg _, hb⟩, ⟨t, ht_pos.le, hred⟩⟩
  have hy_mid : yB + (ρ : ℤ) - 1 < y ∧ y < yT :=
    ⟨by by_contra h; exact hno_in hbot_blue (by omega),
     by by_contra h; exact hno_in htop_blue (by omega)⟩
  obtain ⟨γ, hγ, hhead, hlast, hch, _, _, _, _, _, _, _, hnb⟩ :=
    exists_red_chain_of_stateAt_eq_red hr ht_pos.le hred
  have hcol : ∀ z ∈ γ, z.1 = x :=
    fun z hz ↦ ((isChain_vertNbhd_bounds hγ hch).1 z hz).trans (congrArg Prod.fst hlast)
  have hhead_out : gapHeight ρ N r (k₁, k₂) < |(γ.head hγ).2| := by
    by_contra hle; push Not at hle
    exact hxsafe (γ.head hγ).2 (Finset.mem_Icc.mpr (abs_le.mp hle))
      (by rw [← hcol (γ.head hγ) (List.head_mem hγ), Prod.mk.eta]; exact hhead)
  have hivt : ∀ {y₀ : ℤ}, (∀ i ∈ Finset.range ρ,
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (T_fill : ℝ) (x, y₀ + (i : ℤ)) = .blue) →
      (((γ.head hγ).2 > y₀ + (ρ : ℤ) - 1 ∧ y < y₀) ∨
        ((γ.head hγ).2 < y₀ ∧ y > y₀ + (ρ : ℤ) - 1)) → False := fun {y₀} hbl hdir ↦ by
    obtain ⟨z, hz, hza, hzb⟩ := isChain_discrete_ivt y₀ (y₀ + (ρ : ℤ) - 1) (by omega) γ hγ
      (hch.imp fun _ _ huv ↦ by
        have hm := mem_vertNbhd_iff.mp huv; simp only [Prod.snd_sub] at hm; rw [abs_le]; omega)
      (by rwa [hlast])
    exact hnb z hz (T_fill : ℝ) ((Prod.ext (hcol z hz)
      (by omega : z.2 = y₀ + ((z.2 - y₀).toNat : ℤ)) : z = (x, y₀ + ((z.2 - y₀).toNat : ℤ))) ▸
        hbl (z.2 - y₀).toNat (Finset.mem_range.mpr (by omega)))
  rcases lt_abs.mp hhead_out with _ | _
  · exact hivt htop_blue (Or.inl ⟨by omega, hy_mid.2⟩)
  · exact hivt hbot_blue (Or.inr ⟨by omega, hy_mid.1⟩)

/-- Deterministic protection lemma: if a finite covering family of gap intervals `[k₁, k₂]`
between successful boxes covers `[0, kR)` and contains no `τ` consecutive initial red columns in
`[k₁ * N, (k₂ + 1) * N - 1] × [-H, H]` (with `H = (⌈ρ / r⌉₊ + 2) * (k₂ - k₁ + 1) * N`), column `0`
is red-free on `[-H₀, H₀]` for a gap covering `0`, and `ω (xSeed, 0) = .blue` for some
`xSeed ≤ M₀ < kR * N`, then `(0, 0)` is eventually blue. -/
theorem oneDimLongRange_eventuallyBlue_of_safe {ρ τ N M₀ xSeed : ℕ} {r : ℝ}
    (hρ : 1 ≤ ρ) (hτ : 1 ≤ τ) (hr : 0 < r) (hN : τ ≤ N) {kR : ℤ}
    (hkR : (M₀ : ℤ) < kR * (N : ℤ)) (hxSeed : xSeed ≤ M₀)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hSeed : ω ((xSeed : ℤ), 0) = .blue)
    (gaps : Finset (ℤ × ℤ))
    (hgaps : ∀ g ∈ gaps, g.1 < g.2 ∧
      oneDimBoxSuccessBool N ρ g.1 (fun z ↦ decide (ω z = .blue)) ∧
      oneDimBoxSuccessBool N ρ g.2 (fun z ↦ decide (ω z = .blue)) ∧
      let H : ℤ := ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℤ) * ((g.2 - g.1).toNat + 1 : ℤ) * (N : ℤ)
      ∀ x₀ : ℤ, g.1 * (N : ℤ) ≤ x₀ →
        x₀ + (τ : ℤ) - 1 ≤ (g.2 + 1) * (N : ℤ) - 1 →
        ∃ j ∈ Finset.range τ, ∀ y ∈ Finset.Icc (-H) H, ω (x₀ + (j : ℤ), y) ≠ .red)
    (hcover : ∀ k : ℤ, 0 ≤ k → k < kR → ∃ g ∈ gaps, g.1 ≤ k ∧ k < g.2)
    (hsafe0 : ∃ g₀ ∈ gaps, g₀.1 ≤ 0 ∧ 0 ≤ g₀.2 ∧
      let H₀ : ℤ :=
        ((⌈(ρ : ℝ) / r⌉₊ + 2 : ℕ) : ℤ) * ((g₀.2 - g₀.1).toNat + 1 : ℤ) * (N : ℤ)
      ∀ y ∈ Finset.Icc (-H₀) H₀, ω (0, y) ≠ .red) :
    eventuallyBlue (horizNbhd τ) (vertNbhd ρ) r ω coin (0, 0) := by
  let safeInGaps : ℤ → Prop := fun x ↦
    ∃ g ∈ gaps, g.1 * (N : ℤ) ≤ x ∧ x ≤ (g.2 + 1) * (N : ℤ) - 1 ∧
      ∀ y ∈ Finset.Icc (-gapHeight ρ N r g) (gapHeight ρ N r g), ω (x, y) ≠ .red
  have hsafe_never_red : ∀ x : ℤ, safeInGaps x → ∀ y ∈ Finset.Icc (-(ρ : ℤ)) (ρ : ℤ),
      ∀ t : ℝ, stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin t (x, y) ≠ .red := by
    rintro x ⟨g, hg, hxg1, hxg2, hxsafe⟩ y hy t
    obtain ⟨hglt, hsuc1, _, hnoTau⟩ := hgaps g hg
    exact single_gap_safe_col_never_red hρ hτ hr hglt coin hsuc1 hnoTau x
      (Finset.mem_Icc.mpr ⟨hxg1, hxg2⟩) hxsafe y hy t
  have hN_pos : 1 ≤ N := le_trans hτ hN
  have hsafe0' : safeInGaps 0 := by
    obtain ⟨g₀, hg₀, h1, h2, hsafe⟩ := hsafe0; exact ⟨g₀, hg₀, by nlinarith, by nlinarith, hsafe⟩
  have hind : ∀ d : ℕ, ∀ x : ℕ, x + d = xSeed → (d = 0 ∨ safeInGaps (x : ℤ)) →
      stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin (d : ℝ) ((x : ℤ), 0) = .blue := by
    intro d; induction d using Nat.strong_induction_on with | ind d ih =>
      intro x hxd hok
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simpa [show x = xSeed by omega, stateAt_zero] using hSeed
      · have hxsafe : safeInGaps (x : ℤ) := hok.resolve_left hd_pos.ne'
        have hinit : ω ((x : ℤ), 0) ≠ .red := by
          simpa [stateAt_zero] using hsafe_never_red (x : ℤ) hxsafe 0
            (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 0
        have hnoRed : ∀ yv ∈ vertNbhd ρ, ∀ s' : ℝ, 0 ≤ s' → s' < (d : ℝ) →
            stateAt (horizNbhd τ) (vertNbhd ρ) r ω coin s' (((x : ℤ), 0) + yv) ≠ .red :=
          fun yv hyv s' _ _ ↦ by
            have hm := mem_vertNbhd_iff.mp hyv
            rw [show ((x : ℤ), (0 : ℤ)) + yv = ((x : ℤ), yv.2) by ext <;> simp [hm.1]]
            exact hsafe_never_red (x : ℤ) hxsafe yv.2 (Finset.mem_Icc.mpr ⟨hm.2.1, hm.2.2⟩) s'
        by_cases hd_tau : d ≤ τ
        · exact stateAt_eq_blue_of_no_red_step hr hd_pos (by positivity) le_rfl
            (b := (((xSeed : ℤ) - (x : ℤ)), 0))
            (by rw [mem_horizNbhd_iff]; exact ⟨by omega, by omega, rfl⟩)
            (by simpa [show ((x : ℤ), (0 : ℤ)) + (((xSeed : ℤ) - (x : ℤ)), 0) =
              ((xSeed : ℤ), 0) by ext <;> simp, stateAt_zero] using hSeed) hinit hnoRed
        · let q : ℤ := ((x + 1 : ℕ) : ℤ) / (N : ℤ)
          have hqN : q * (N : ℤ) ≤ ((x + 1 : ℕ) : ℤ) ∧
              ((x + 1 : ℕ) : ℤ) < (q + 1) * (N : ℤ) := by
            have := Int.mul_ediv_add_emod ((x + 1 : ℕ) : ℤ) N
            have := Int.emod_nonneg ((x + 1 : ℕ) : ℤ) (by omega : (N : ℤ) ≠ 0)
            have := Int.emod_lt_of_pos ((x + 1 : ℕ) : ℤ) (by omega : (0 : ℤ) < N)
            constructor <;> nlinarith
          have hqkR : q < kR := by
            nlinarith [show ((x + 1 : ℕ) : ℤ) ≤ (M₀ : ℤ) by
              exact_mod_cast show x + 1 ≤ M₀ by omega]
          obtain ⟨g, hg, hg1, hg2⟩ := hcover q (Int.ediv_nonneg (by omega) (by omega)) hqkR
          obtain ⟨_, _, _, hnoTau⟩ := hgaps g hg
          have hwinR : ((x + 1 : ℕ) : ℤ) + (τ : ℤ) - 1 ≤ (g.2 + 1) * (N : ℤ) - 1 := by
            nlinarith [show (τ : ℤ) ≤ (N : ℤ) by exact_mod_cast hN]
          obtain ⟨j, hj, hjsafe⟩ := hnoTau ((x + 1 : ℕ) : ℤ) (by nlinarith) hwinR
          rw [Finset.mem_range] at hj
          let x' : ℕ := x + 1 + j; let d' : ℕ := d - 1 - j; have hd'_lt : d' < d := by omega
          have hj_lt : (j : ℤ) < (τ : ℤ) := by exact_mod_cast hj
          have hg1N : g.1 * (N : ℤ) ≤ q * (N : ℤ) := mul_le_mul_of_nonneg_right hg1 (by omega)
          have hx'safe : safeInGaps (x' : ℤ) :=
            ⟨g, hg, by dsimp only [x']; push_cast; omega, by dsimp only [x']; push_cast; omega,
              fun y hy ↦ (show ((x' : ℤ), y) = (((x + 1 : ℕ) : ℤ) + (j : ℤ), y) from
                Prod.ext (by dsimp only [x']; push_cast; ring) rfl) ▸
                hjsafe y (by dsimp only [gapHeight] at hy; exact hy)⟩
          exact stateAt_eq_blue_of_no_red_step hr hd_pos (by exact_mod_cast hd'_lt) le_rfl
            (b := (((x' : ℤ) - (x : ℤ)), 0))
            (by rw [mem_horizNbhd_iff]; exact ⟨by dsimp only [x']; push_cast; omega,
              by dsimp only [x']; push_cast; omega, rfl⟩)
            ((show ((x : ℤ), (0 : ℤ)) + (((x' : ℤ) - (x : ℤ)), 0) = ((x' : ℤ), 0) by
              ext <;> simp) ▸ ih d' hd'_lt x' (by dsimp only [x', d']; omega) (Or.inr hx'safe))
            hinit hnoRed
  exact ⟨(xSeed : ℝ), Nat.cast_nonneg xSeed, hind xSeed 0 (Nat.zero_add xSeed) (Or.inr hsafe0')⟩

end OneDimDeterministicProtection

section OneDimErratum

private lemma stateJustBefore_nat_one (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) : stateJustBefore B R 1 ω coin 1 = ω := by
  classical
  have he : (eventTimes 1 1).filter (fun τ ↦ decide (τ < 1)) = [] :=
    List.filter_eq_nil_iff.mpr fun τ hτ ↦ by
      rw [mem_eventTimes_iff_le one_pos] at hτ
      have hlt : ¬ τ < 1 := not_lt.mpr (by
        rcases hτ.2 with ⟨_, hn, rfl⟩ | ⟨k, hk, rfl⟩
        · exact_mod_cast hn
        · simpa using (by exact_mod_cast hk : (1 : ℝ) ≤ k))
      simp [hlt]
  rw [stateJustBefore_def, he, List.foldl_nil]

/-- Counterexample to `main.tex` line 1093: with `ρ = 1`, `τ = 3`, `r = 1`, `M₀ = 8`,
`coin ≡ true`, and initial red sites at `(5, 1), (6, 1), (2, 2), (3, 2), (0, 3)` and blue at
`(8, 0)`, no `3` consecutive columns on `ℤ × {0}` are ever red at any time `t : ℝ`, yet
`(0, 0)` turns red at `t = 3` and is never blue. -/
theorem oneDimLongRange_erratum_tau_div_insufficient :
    ∃ (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool),
      ω (8, 0) = .blue ∧
      (∀ t : ℝ, ∀ x : ℤ, ∃ j ∈ Finset.range 3,
        stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (x + (j : ℤ), 0) ≠ .red) ∧
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin 3 (0, 0) = .red ∧
      ¬ eventuallyBlue (horizNbhd 3) (vertNbhd 1) 1 ω coin (0, 0) := by
  let ω : ℤ × ℤ → SiteColor := fun z ↦ if z = (8, 0) then .blue else
    if z = (5, 1) ∨ z = (6, 1) ∨ z = (2, 2) ∨ z = (3, 2) ∨ z = (0, 3) then .red else .empty
  let coin : ℤ × ℤ → Bool := fun _ ↦ true
  have hω_red : ∀ z, ω z = .red → z.1 = 0 ∨ z.1 = 2 ∨ z.1 = 3 ∨ z.1 = 5 ∨ z.1 = 6 := fun z hz ↦ by
    dsimp only [ω] at hz; split_ifs at hz with h1 h2
    rcases h2 with rfl | rfl | rfl | rfl | rfl <;> simp
  have hω_blue : ∀ z, ω z = .blue → z = (8, 0) := fun z hz ↦ by
    dsimp only [ω] at hz; split_ifs at hz; assumption
  have hno3 : ∀ t : ℝ, ∀ x : ℤ, ∃ j ∈ Finset.range 3,
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (x + (j : ℤ), 0) ≠ .red := fun t x ↦ by
    have hrc : ∀ u : ℤ, stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (u, 0) = .red →
        u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6 := fun u hr ↦ by
      rcases le_or_gt t 0 with ht0 | ht_pos
      · rw [stateAt_of_nonpos _ _ one_pos _ _ ht0] at hr; exact hω_red (u, 0) hr
      · obtain ⟨γ, hγ, hh, hl, hc, _⟩ := exists_red_chain_of_stateAt_eq_red one_pos ht_pos.le hr
        have h1 := (isChain_vertNbhd_bounds hγ hc).1 (γ.head hγ) (List.head_mem hγ)
        have h2 := hω_red (γ.head hγ) hh; rwa [h1, hl] at h2
    by_contra h; push Not at h
    have h0 := hrc (x + 0) (h 0 (by decide)); have h1 := hrc (x + 1) (h 1 (by decide))
    have h2 := hrc (x + 2) (h 2 (by decide)); omega
  have hno_blue_off : ∀ (x y : ℤ), y ≠ 0 → ∀ t : ℝ,
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (x, y) ≠ .blue := fun x y hy t hb ↦ by
    rcases le_or_gt t 0 with ht0 | ht_pos
    · rw [stateAt_of_nonpos _ _ one_pos _ _ ht0] at hb
      exact hy (congrArg Prod.snd (hω_blue (x, y) hb))
    · obtain ⟨γ, hγ, hh, hl, hc, _⟩ := exists_blue_chain_of_stateAt_eq_blue one_pos ht_pos.le hb
      have hy0 := (isChain_horizNbhd_bounds hγ hc).1 (γ.head hγ) (List.head_mem hγ)
      rw [hω_blue (γ.head hγ) hh, hl] at hy0; exact hy hy0.symm
  have hblue_reach : ∀ {n : ℕ} {s : ℝ} {x : ℤ}, s = (n : ℝ) →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s (x, 0) = .blue → 8 - 3 * (n : ℤ) ≤ x :=
    fun {n s x} hs hb ↦ by
      obtain ⟨γ, hγ, hh, hl, hc, hl', _⟩ :=
        exists_blue_chain_of_stateAt_eq_blue one_pos (hs ▸ Nat.cast_nonneg n) hb
      have hbd := (isChain_horizNbhd_bounds hγ hc).2; rw [hω_blue (γ.head hγ) hh, hl] at hbd
      have hlen' : ((γ.length - 1 : ℕ) : ℤ) ≤ n := by
        rw [hs] at hl'; exact_mod_cast (by simpa using hl' : γ.length - 1 ≤ n)
      have := abs_le.mp hbd; simp only [Nat.cast_ofNat] at this; nlinarith
  have h_red_step : ∀ {k : ℕ} (s t : ℝ) (x y : ℤ), 1 ≤ k → s < (k : ℝ) → (k : ℝ) ≤ t → y ≠ 0 →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s (x, y + 1) = .red → ω (x, y) ≠ .blue →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (x, y) = .red :=
    fun {k} s t x y hk hs ht hy hp hnb ↦
      stateAt_eq_red_of_no_blue_step one_pos hk (s := s) (t := t) (x := (x, y)) (y := (0, 1))
        (by simpa using hs) (by simpa using ht) (by rw [mem_vertNbhd_iff]; omega)
        (by rw [Prod.mk_add_mk, add_zero]; exact hp) hnb fun b hb s' _ _ ↦ by
          have hm := mem_horizNbhd_iff.mp hb
          rw [show (x, y) + b = (x + b.1, y) by ext <;> simp [hm.2.2]]
          exact hno_blue_off (x + b.1) y hy s'
  have hnot_blue1 : ∀ x : ℤ, x ≤ 6 →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin 1 (x, 0) ≠ .blue := fun x hx hb ↦ by
    by_cases h56 : x = 5 ∨ x = 6
    · have h56_red : stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin 1 (x, 0) = .red := by
        rw [congrFun (stateAt_eq_growthTick_stateJustBefore (horizNbhd 3) (vertNbhd 1) one_pos ω
          coin 1) (x, 0), stateJustBefore_nat_one, growthTick_eq_red_iff]
        refine Or.inr ⟨by dsimp only [ω]; rcases h56 with rfl | rfl <;> decide,
          ⟨1, le_rfl, by norm_num⟩, ⟨(0, 1), by rw [mem_vertNbhd_iff]; omega, ?_⟩, Or.inr rfl⟩
        rcases h56 with rfl | rfl <;> simp [ω]
      rw [h56_red] at hb; exact absurd hb (by decide)
    · have := hblue_reach (n := 1) (by norm_num) hb; omega
  have hno_blue_lt : ∀ {n : ℕ} {s₀ : ℝ} {B : ℤ}, s₀ = (n : ℝ) →
      (∀ x ≤ B, stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s₀ (x, 0) ≠ .blue) →
      ∀ x ≤ B, ∀ s' : ℝ, 0 ≤ s' → s' < ((n + 1 : ℕ) : ℝ) →
        stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s' (x, 0) ≠ .blue :=
    fun {n s₀ B} hs₀ hn x hx s' hs0 hs' hb ↦ by
      rw [stateAt_eq_blue_iff_floor one_pos hs0] at hb
      have hfl : (⌊s'⌋₊ : ℝ) ≤ s₀ := by
        rw [hs₀]; exact_mod_cast Nat.lt_succ_iff.mp ((Nat.floor_lt hs0).mpr hs')
      have hb1 := stateAt_mono_time one_pos hfl (by rw [hb]; decide)
      rw [hb] at hb1; exact hn x hx hb1
  have h_axis_step : ∀ {k : ℕ} (s t : ℝ) (B x : ℤ), 1 ≤ k → s = ((k - 1 : ℕ) : ℝ) →
      t = (k : ℝ) → x + 3 ≤ B →
      (∀ u ≤ B, stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s (u, 0) ≠ .blue) →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin s (x, 1) = .red → ω (x, 0) ≠ .blue →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin t (x, 0) = .red :=
    fun {k} s t B x hk hs ht hxB hnb hprev hω0 ↦
      stateAt_eq_red_of_no_blue_step one_pos hk (s := s) (t := t) (x := (x, 0)) (y := (0, 1))
        (by rw [hs, mul_one]; exact_mod_cast Nat.sub_lt hk one_pos) (by rw [ht, mul_one])
        (by rw [mem_vertNbhd_iff]; omega)
        (by rw [Prod.mk_add_mk, add_zero, zero_add]; exact hprev)
        hω0 fun b hb s' hs0 hs' ↦ by
          have hm := mem_horizNbhd_iff.mp hb
          rw [show (x, (0 : ℤ)) + b = (x + b.1, 0) by ext <;> simp [hm.2.2]]
          have hk' : ((k - 1 + 1 : ℕ) : ℝ) = k := by exact_mod_cast Nat.sub_add_cancel hk
          exact hno_blue_lt (n := k - 1) hs hnb (x + b.1) (by omega) s' hs0 (by linarith)
  have h21_red := h_red_step (k := 1) 0 1 2 1 le_rfl (by norm_num) (by norm_num) (by decide)
    (by simp [stateAt_zero, ω]) (by simp [ω])
  have h31_red := h_red_step (k := 1) 0 1 3 1 le_rfl (by norm_num) (by norm_num) (by decide)
    (by simp [stateAt_zero, ω]) (by simp [ω])
  have h20 := h_axis_step (k := 2) 1 2 6 2 (by decide) (by norm_num) (by norm_num) (by omega)
    hnot_blue1 h21_red (by simp [ω])
  have h30 := h_axis_step (k := 2) 1 2 6 3 (by decide) (by norm_num) (by norm_num) (by omega)
    hnot_blue1 h31_red (by simp [ω])
  have hnot_blue2 : ∀ x : ℤ, x ≤ 3 →
      stateAt (horizNbhd 3) (vertNbhd 1) 1 ω coin 2 (x, 0) ≠ .blue := fun x hx hb ↦ by
    by_cases h23 : x = 2 ∨ x = 3
    · rcases h23 with rfl | rfl <;> [rw [h20] at hb; rw [h30] at hb] <;>
        exact absurd hb (by decide)
    · have := hblue_reach (n := 2) (by norm_num) hb; omega
  have h01_red := h_red_step (k := 2) 1 2 0 1 (by decide) (by norm_num) (by norm_num) (by decide)
    (h_red_step (k := 1) 0 1 0 2 le_rfl (by norm_num) (by norm_num) (by decide)
      (by simp [stateAt_zero, ω]) (by simp [ω])) (by simp [ω])
  have h00 := h_axis_step (k := 3) 2 3 3 0 (by decide) (by norm_num) (by norm_num) (by omega)
    hnot_blue2 h01_red (by simp [ω])
  exact ⟨ω, coin, by simp [ω], hno3, h00, fun hb ↦
    not_eventuallyBlue_and_eventuallyRed one_pos ⟨hb, ⟨3, by norm_num, h00⟩⟩⟩

end OneDimErratum

end Papers.arxiv_2405_14723
