module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.SafraStep
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.WellFounded

/-!
# Safra's Determinization Theorem (Soundness and Completeness)

Proves **Safra's Determinization Theorem (1988)** for the computable deterministic Muller
automaton `nbaToDMA B` constructed in `SafraStep.lean`: for every nondeterministic Büchi word
automaton `B : NBA A n` and infinite word `w : ℕ → A`,
`(nbaToDMA B).Accepts w ↔ B.Accepts w`.

## Main results

- `Papers.arxiv_2401_06596.nbaToDMA_accepts_iff`: soundness and completeness of Safra's
  determinization construction from nondeterministic Büchi automata to deterministic Muller
  automata.
-/

namespace Papers.arxiv_2401_06596

/-! ### Soundness (`nbaToDMA B` accepts `w` → `B` accepts `w`) -/

/-- A valid finite run segment of `B` on `w` from time `k₁` to `k₂` (`k₁ ≤ k₂`). -/
private def HasSeg {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    (k₁ : ℕ) (q₁ : Fin n) (k₂ : ℕ) (q₂ : Fin n) : Prop :=
  ∃ r : ℕ → Fin n, r k₁ = q₁ ∧ r k₂ = q₂ ∧
    ∀ j, k₁ ≤ j → j < k₂ → r (j + 1) ∈ B.step (r j) (w j)

/-- A valid finite run segment of `B` on `w` from `(k₁, q₁)` to `(k₂, q₂)` visiting at least one
accepting state at some time `m` with `k₁ < m ≤ k₂`. -/
private def HasAccSeg {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    (k₁ : ℕ) (q₁ : Fin n) (k₂ : ℕ) (q₂ : Fin n) : Prop :=
  ∃ r : ℕ → Fin n, r k₁ = q₁ ∧ r k₂ = q₂ ∧
    (∀ j, k₁ ≤ j → j < k₂ → r (j + 1) ∈ B.step (r j) (w j)) ∧
    ∃ m, k₁ < m ∧ m ≤ k₂ ∧ B.acc (r m) = true

private theorem hasSeg_refl {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) (k : ℕ) (q : Fin n) :
    HasSeg B w k q k q :=
  ⟨fun _ => q, rfl, rfl, fun _ h1 h2 => absurd h2 (not_lt_of_ge h1)⟩

private theorem hasSeg_step {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    {k₁ k₂ : ℕ} {q₁ q₂ q₃ : Fin n} (hle : k₁ ≤ k₂)
    (h : HasSeg B w k₁ q₁ k₂ q₂) (hstep : q₃ ∈ B.step q₂ (w k₂)) :
    HasSeg B w k₁ q₁ (k₂ + 1) q₃ := by
  rcases h with ⟨r, hr1, hr2, hrun⟩
  refine ⟨fun j => if j ≤ k₂ then r j else q₃, by simp [hle, hr1],
    by simp [Nat.not_succ_le_self], fun j hj1 hj2 => ?_⟩
  by_cases heq : j = k₂
  · subst heq; simp [Nat.not_succ_le_self, hr2, hstep]
  · have hlt : j < k₂ := by omega
    simp [le_of_lt hlt, show j + 1 ≤ k₂ by omega, hrun j hj1 hlt]

private theorem hasAccSeg_step {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    {k₁ k₂ : ℕ} {q₁ q₂ q₃ : Fin n} (hle : k₁ ≤ k₂)
    (h : HasAccSeg B w k₁ q₁ k₂ q₂) (hstep : q₃ ∈ B.step q₂ (w k₂)) :
    HasAccSeg B w k₁ q₁ (k₂ + 1) q₃ := by
  rcases h with ⟨r, hr1, hr2, hrun, m, hm1, hm2, hmacc⟩
  refine ⟨fun j => if j ≤ k₂ then r j else q₃, by simp [hle, hr1],
    by simp [Nat.not_succ_le_self], fun j hj1 hj2 => ?_,
    m, hm1, by omega, by simp [hm2, hmacc]⟩
  by_cases heq : j = k₂
  · subst heq; simp [Nat.not_succ_le_self, hr2, hstep]
  · have hlt : j < k₂ := by omega
    simp [le_of_lt hlt, show j + 1 ≤ k₂ by omega, hrun j hj1 hlt]

private theorem hasAccSeg_of_hasSeg_acc {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    {k₁ k₂ : ℕ} {q₁ q₂ q₃ : Fin n} (hle : k₁ ≤ k₂)
    (h : HasSeg B w k₁ q₁ k₂ q₂) (hstep : q₃ ∈ B.step q₂ (w k₂)) (hacc : B.acc q₃ = true) :
    HasAccSeg B w k₁ q₁ (k₂ + 1) q₃ := by
  rcases h with ⟨r, hr1, hr2, hrun⟩
  refine ⟨fun j => if j ≤ k₂ then r j else q₃, by simp [hle, hr1],
    by simp [Nat.not_succ_le_self], fun j hj1 hj2 => ?_,
    k₂ + 1, by omega, le_rfl, by simp [Nat.not_succ_le_self, hacc]⟩
  by_cases heq : j = k₂
  · subst heq; simp [Nat.not_succ_le_self, hr2, hstep]
  · have hlt : j < k₂ := by omega
    simp [le_of_lt hlt, show j + 1 ≤ k₂ by omega, hrun j hj1 hlt]

/-- Every state in the root label at time `k` is reachable from `B.init` at time `0`. -/
private theorem reachable_of_mem_root_label {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) :
    ∀ k T, ((nbaToDMA B).run w k).tree = some T →
      ∀ q ∈ T.label, ∃ q₀ ∈ B.init, HasSeg B w 0 q₀ k q := by
  intro k
  induction k with
  | zero =>
    intro T hT q hq
    by_cases hne : B.init.Nonempty
    · have hpos : 0 < 2 * n := by rcases hne with ⟨q₀, _⟩; have := q₀.isLt; omega
      have h0 : ((nbaToDMA B).run w 0).tree = some (.mk ⟨0, hpos⟩ B.init false []) :=
        safraInit_tree_of_nonempty B hne hpos
      rw [h0, Option.some.injEq] at hT; subst hT
      exact ⟨q, hq, hasSeg_refl B w 0 q⟩
    · rw [show ((nbaToDMA B).run w 0).tree = none from safraInit_tree_of_empty B hne] at hT
      cases hT
  | succ k ih =>
    intro T' hT' q' hq'
    cases hrun : ((nbaToDMA B).run w k).tree with
    | none =>
      have hnone : ((nbaToDMA B).run w (k + 1)).tree = none := by
        rw [nbaToDMA_run_succ_tree, hrun]
      rw [hnone] at hT'; cases hT'
    | some T =>
      have hstep : safraStepRaw B (w k) T = some T' := by
        have h1 := nbaToDMA_run_succ_tree B w k
        rw [hrun] at h1; exact h1.symm.trans hT'
      have hlbl' : T'.label = T.label.biUnion fun q => B.step q (w k) :=
        ((safraStepRaw_root_spec B (w k) T).2 T' hstep).2
      rw [hlbl'] at hq'
      rcases Finset.mem_biUnion.mp hq' with ⟨q, hqT, hqstep⟩
      rcases ih T hrun q hqT with ⟨q₀, hq₀, hseg⟩
      exact ⟨q₀, hq₀, hasSeg_step B w (Nat.zero_le k) hseg hqstep⟩

/-- Pigeonhole helper on a finite set: any function `g : ℕ → α` landing in a `Finset s` takes
some value in `s` infinitely often. -/
private theorem exists_inf_mem_finset {α : Type*} {s : Finset α}
    (g : ℕ → α) (hg : ∀ k, g k ∈ s) : ∃ x ∈ s, ∀ K, ∃ k ≥ K, g k = x := by
  classical
  by_contra hno
  push Not at hno
  choose bnd hbnd using fun x : {x // x ∈ s} => hno x.1 x.2
  let K := s.attach.sup bnd
  have hmem : g K ∈ s := hg K
  have hle : bnd ⟨g K, hmem⟩ ≤ K := Finset.le_sup (Finset.mem_attach _ ⟨g K, hmem⟩)
  exact hbnd ⟨g K, hmem⟩ K hle rfl

/-- Soundness direction of Safra's theorem: if `nbaToDMA B` accepts `w`, then `B` accepts `w`. -/
private theorem nbaToDMA_sound {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    (hacc : (nbaToDMA B).Accepts w) : B.Accepts w := by
  let M := nbaToDMA B
  let run := M.run w
  rcases hacc with ⟨S, hS_iff, hS_acc⟩
  rw [nbaToDMA_acceptsSet_eq_true_iff] at hS_acc
  rcases hS_acc with ⟨v, ⟨s_g, hs_g, hgreen_g⟩, hall_has⟩
  have hS_fin : ∃ N, ∀ k ≥ N, run k ∈ S := by
    have hnot : ∀ s : SafraState n, s ∉ S → ∃ N, ∀ k ≥ N, run k ≠ s := by
      intro s hs
      have hno : ¬ OccursInfOften run s := fun h => hs ((hS_iff s).mpr h)
      rw [occursInfOften_iff] at hno; push Not at hno; exact hno
    choose Bnd hBnd using fun s : {s : SafraState n // s ∉ S} => hnot s.1 s.2
    refine ⟨Finset.univ.sup Bnd, fun k hk => ?_⟩
    by_contra hnotS
    exact hBnd ⟨run k, hnotS⟩ k (le_trans (Finset.le_sup (Finset.mem_univ _)) hk) rfl
  rcases hS_fin with ⟨N, hN⟩
  have hhas : ∀ k ≥ N, ∃ T u, (run k).tree = some T ∧ T.findNode v = some u := fun k hk =>
    hasName_eq_true_iff.mp (hall_has (run k) (hN k hk))
  have hinf_green : ∀ K ≥ N, ∃ k ≥ K, ∃ T u, (run k).tree = some T ∧ T.findNode v = some u ∧
      u.green = true := by
    intro K _
    have hinf_sg : OccursInfOften run s_g := (hS_iff s_g).mp hs_g
    rcases hinf_sg K with ⟨k, hk, hrun_eq⟩
    refine ⟨k, hk, ?_⟩
    have hg := hgreen_g
    rw [← hrun_eq] at hg
    exact isGreenNode_eq_true_iff.mp hg
  let nodeAt (k : ℕ) : RawTree n :=
    if hk : k ≥ N then (hhas k hk).choose_spec.choose else .mk v ∅ false []
  have hnodeAt_spec : ∀ k ≥ N, ∃ T, (run k).tree = some T ∧ T.findNode v = some (nodeAt k) := by
    intro k hk; dsimp only [nodeAt]; simp only [hk, ↓reduceDIte]
    exact ⟨(hhas k hk).choose, (hhas k hk).choose_spec.choose_spec⟩
  have hnodeAt_unique : ∀ k ≥ N, ∀ {T u}, (run k).tree = some T → T.findNode v = some u →
      u = nodeAt k := by
    intro k hk T u hT hu
    rcases hnodeAt_spec k hk with ⟨T', hT', hu'⟩
    rw [hT] at hT'; cases hT'; rw [hu] at hu'; exact Option.some.inj hu'
  have hnodeAt_ne : ∀ k ≥ N, (nodeAt k).label.Nonempty := by
    intro k hk
    rcases hnodeAt_spec k hk with ⟨T, hT, hu⟩
    have hval := (run k).valid
    rw [hT] at hval
    have hloc := RawTree.findNode_localValid (isSafraTreeB_eq_true_iff.mp hval).2 hu
    cases hu_mk : nodeAt k with
    | mk nm lbl g cs =>
      rw [hu_mk, RawTree.localValid_eq_true_iff] at hloc
      exact hloc.1
  have htrack : ∀ k ≥ N,
      let u := nodeAt k
      let u' := nodeAt (k + 1)
      let img : Finset (Fin n) → Finset (Fin n) := fun X => X.biUnion fun q => B.step q (w k)
      ∃ S_anc, u'.label = img u.label \ S_anc ∧
        (u'.green = true → u'.children = [] ∧
          u'.label =
            (img (childrenUnion u.children) ∪ (img u.label).filter (fun q => B.acc q = true)) \
              S_anc) ∧
        (u'.green = false →
          childrenUnion u'.children =
            (img (childrenUnion u.children) ∪ (img u.label).filter (fun q => B.acc q = true)) \
              S_anc) := by
    intro k hk
    rcases hnodeAt_spec k hk with ⟨T, hT, hu⟩
    rcases hnodeAt_spec (k + 1) (by omega) with ⟨T', hT', hu'⟩
    have hval := (run k).valid
    rw [hT] at hval; dsimp only at hval
    have hstep : safraStepRaw B (w k) T = some T' := by
      have h1 := nbaToDMA_run_succ_tree B w k
      rw [hT] at h1; exact h1.symm.trans hT'
    rcases safraStepRaw_track_node B (w k) hval hstep hu hu' with ⟨S_anc, h1, h2, h3⟩
    exact ⟨S_anc, h1, h2, fun hng => (h3 hng).1⟩
  have hseg_label : ∀ k₁ ≥ N, ∀ k₂ ≥ k₁, ∀ q ∈ (nodeAt k₂).label,
      ∃ q₁ ∈ (nodeAt k₁).label, HasSeg B w k₁ q₁ k₂ q := by
    intro k₁ hk₁ k₂ hk₂
    rcases Nat.exists_eq_add_of_le hk₂ with ⟨d, rfl⟩
    clear hk₂
    induction d with
    | zero =>
      intro q hq
      exact ⟨q, by simpa using hq, hasSeg_refl B w (k₁ + 0) q⟩
    | succ d ihd =>
      intro q' hq'
      rcases htrack (k₁ + d) (by omega) with ⟨S_anc, hlbl, _, _⟩
      have hq'1 : q' ∈ (nodeAt (k₁ + d + 1)).label := by simpa [Nat.add_assoc] using hq'
      rw [hlbl] at hq'1
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hq'1).1 with ⟨q, hq, hstep⟩
      rcases ihd q hq with ⟨q₁, hq₁, hseg⟩
      exact ⟨q₁, hq₁, hasSeg_step B w (Nat.le_add_right k₁ d) hseg hstep⟩
  have hgreen_to_green : ∀ k₁ ≥ N + 1, ∀ k₂ > k₁,
      (nodeAt k₁).green = true → (nodeAt k₂).green = true →
      (∀ j, k₁ < j → j < k₂ → (nodeAt j).green = false) →
      ∀ q₂ ∈ (nodeAt k₂).label,
        ∃ q₁ ∈ (nodeAt k₁).label, HasAccSeg B w k₁ q₁ k₂ q₂ := by
    intro k₁ hk₁ k₂ hk₂ hg1 hg2 hmid
    have hcs1_emp : (nodeAt k₁).children = [] := by
      rcases htrack (k₁ - 1) (by omega) with ⟨_, _, htr_g, _⟩
      have h1 : k₁ - 1 + 1 = k₁ := by omega
      have hg1' : (nodeAt (k₁ - 1 + 1)).green = true := by simpa [h1] using hg1
      simpa [h1] using (htr_g hg1').1
    have hchildren_acc : ∀ d, k₁ + d < k₂ →
        ∀ q ∈ childrenUnion (nodeAt (k₁ + d)).children,
          ∃ q₁ ∈ (nodeAt k₁).label, HasAccSeg B w k₁ q₁ (k₁ + d) q := by
      intro d
      induction d with
      | zero =>
        intro _ q hq
        have hq' : q ∈ childrenUnion (nodeAt k₁).children := by simpa using hq
        rw [hcs1_emp] at hq'
        rcases (mem_childrenUnion [] q).mp hq' with ⟨c, hc, _⟩
        cases hc
      | succ d ihd =>
        intro hlt q' hq'
        have hng : (nodeAt (k₁ + d + 1)).green = false :=
          hmid (k₁ + d + 1) (by omega) (by omega)
        rcases htrack (k₁ + d) (by omega) with ⟨S_anc, _, _, htr_ng⟩
        have hcu := htr_ng hng
        have hq'1 : q' ∈ childrenUnion (nodeAt (k₁ + d + 1)).children := by
          simpa [Nat.add_assoc] using hq'
        rw [hcu, Finset.mem_sdiff, Finset.mem_union] at hq'1
        rcases hq'1.1 with hfrom_ch | hfrom_acc
        · rcases Finset.mem_biUnion.mp hfrom_ch with ⟨q, hq, hstep⟩
          rcases ihd (by omega) q hq with ⟨q₁, hq₁, haccseg⟩
          exact ⟨q₁, hq₁, by
            simpa [Nat.add_assoc] using hasAccSeg_step B w (by omega) haccseg hstep⟩
        · rcases Finset.mem_filter.mp hfrom_acc with ⟨hqimg, hacc_q'⟩
          rcases Finset.mem_biUnion.mp hqimg with ⟨q, hq, hstep⟩
          rcases hseg_label k₁ (by omega) (k₁ + d) (by omega) q hq with ⟨q₁, hq₁, hseg⟩
          exact ⟨q₁, hq₁, by
            simpa [Nat.add_assoc] using
              hasAccSeg_of_hasSeg_acc B w (by omega) hseg hstep hacc_q'⟩
    intro q₂ hq₂
    rcases htrack (k₂ - 1) (by omega) with ⟨S_anc, _, htr_g, _⟩
    have h2 : k₂ - 1 + 1 = k₂ := by omega
    have hg2' : (nodeAt (k₂ - 1 + 1)).green = true := by simpa [h2] using hg2
    have hlbl2 := (htr_g hg2').2
    have hq2' : q₂ ∈ (nodeAt (k₂ - 1 + 1)).label := by simpa [h2] using hq₂
    rw [hlbl2, Finset.mem_sdiff, Finset.mem_union] at hq2'
    rcases hq2'.1 with hfrom_ch | hfrom_acc
    · rcases Finset.mem_biUnion.mp hfrom_ch with ⟨q, hq, hstep⟩
      have hd_eq : k₁ + (k₂ - 1 - k₁) = k₂ - 1 := by omega
      have hq' : q ∈ childrenUnion (nodeAt (k₁ + (k₂ - 1 - k₁))).children := by
        simpa [hd_eq] using hq
      rcases hchildren_acc (k₂ - 1 - k₁) (by omega) q hq' with ⟨q₁, hq₁, haccseg⟩
      have hstep' : q₂ ∈ B.step q (w (k₁ + (k₂ - 1 - k₁))) := by simpa [hd_eq] using hstep
      have hres := hasAccSeg_step B w (by omega) haccseg hstep'
      exact ⟨q₁, hq₁, by simpa [show k₁ + (k₂ - 1 - k₁) + 1 = k₂ by omega] using hres⟩
    · rcases Finset.mem_filter.mp hfrom_acc with ⟨hqimg, hacc_q₂⟩
      rcases Finset.mem_biUnion.mp hqimg with ⟨q, hq, hstep⟩
      rcases hseg_label k₁ (by omega) (k₂ - 1) (by omega) q hq with ⟨q₁, hq₁, hseg⟩
      have hres := hasAccSeg_of_hasSeg_acc B w (by omega) hseg hstep hacc_q₂
      exact ⟨q₁, hq₁, by simpa [h2] using hres⟩
  have hnext_green : ∀ K : ℕ, ∃ k ≥ max K (N + 1), (nodeAt k).green = true ∧
      ∀ j, max K (N + 1) ≤ j → j < k → (nodeAt j).green = false := by
    intro K
    have hex : ∃ k, k ≥ max K (N + 1) ∧ (nodeAt k).green = true := by
      rcases hinf_green (max K (N + 1)) (by omega) with ⟨k, hk, T, u, hT, hu, hg⟩
      exact ⟨k, hk, by rw [← hnodeAt_unique k (by omega) hT hu]; exact hg⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    refine ⟨k, hk_spec.1, hk_spec.2, fun j hj1 hj2 => ?_⟩
    have hnot := Nat.find_min hex hj2
    by_contra hne
    have htrue : (nodeAt j).green = true := by
      cases hval : (nodeAt j).green <;> simp_all
    exact hnot ⟨hj1, htrue⟩
  let Gtime : ℕ → ℕ := Nat.rec (hnext_green (N + 1)).choose
    (fun _ prev => (hnext_green (prev + 1)).choose)
  have hG0 : Gtime 0 = (hnext_green (N + 1)).choose := rfl
  have hGs : ∀ i, Gtime (i + 1) = (hnext_green (Gtime i + 1)).choose := fun _ => rfl
  have hGtime_ge : ∀ i, Gtime i ≥ N + 1 := by
    intro i
    cases i with
    | zero => rw [hG0]; have := (hnext_green (N + 1)).choose_spec.1; omega
    | succ i' => rw [hGs]; have := (hnext_green (Gtime i' + 1)).choose_spec.1; omega
  have hGtime_step : ∀ i, Gtime i < Gtime (i + 1) ∧ (nodeAt (Gtime i)).green = true ∧
      ∀ j, Gtime i < j → j < Gtime (i + 1) → (nodeAt j).green = false := by
    intro i
    have hgi_ge : Gtime i ≥ N + 1 := hGtime_ge i
    have hgi_green : (nodeAt (Gtime i)).green = true := by
      cases i with
      | zero => rw [hG0]; exact (hnext_green (N + 1)).choose_spec.2.1
      | succ i' => rw [hGs]; exact (hnext_green (Gtime i' + 1)).choose_spec.2.1
    have hnext := (hnext_green (Gtime i + 1)).choose_spec
    refine ⟨by rw [hGs]; omega, hgi_green, fun j hj1 hj2 => ?_⟩
    rw [hGs] at hj2
    exact hnext.2.2 j (by omega) hj2
  have hGtime_mono : ∀ i j, i ≤ j → Gtime i ≤ Gtime j := by
    intro i j hij
    have hdiff : j = i + (j - i) := by omega
    rw [hdiff]; generalize j - i = d
    induction d with
    | zero => simp
    | succ d ihd => exact le_trans ihd (le_of_lt (hGtime_step (i + d)).1)
  let L (i : ℕ) : Finset (Fin n) := (nodeAt (Gtime i)).label
  have hL_ne : ∀ i, (L i).Nonempty := fun i => hnodeAt_ne (Gtime i) (by have := hGtime_ge i; omega)
  have hL_pred : ∀ i, ∀ q₂ ∈ L (i + 1), ∃ q₁ ∈ L i,
      HasAccSeg B w (Gtime i) q₁ (Gtime (i + 1)) q₂ := fun i q₂ hq₂ =>
    hgreen_to_green (Gtime i) (hGtime_ge i) (Gtime (i + 1)) (hGtime_step i).1
      (hGtime_step i).2.1 (hGtime_step (i + 1)).2.1 (hGtime_step i).2.2 q₂ hq₂
  let ChainAcc : ℕ → Fin n → ℕ → Fin n → Prop := fun i q j q' =>
    i ≤ j ∧ ∃ f : ℕ → Fin n, f i = q ∧ f j = q' ∧
      ∀ m, i ≤ m → m < j → f m ∈ L m ∧
        HasAccSeg B w (Gtime m) (f m) (Gtime (m + 1)) (f (m + 1))
  have hChain_back : ∀ i j, i ≤ j → ∀ q' ∈ L j, ∃ q ∈ L i, ChainAcc i q j q' := by
    intro i j hij
    rcases Nat.exists_eq_add_of_le hij with ⟨d, rfl⟩
    induction d with
    | zero =>
      intro q' hq'
      exact ⟨q', by simpa using hq', le_rfl, fun _ => q', rfl, rfl,
        fun m h1 h2 => absurd h2 (not_lt_of_ge h1)⟩
    | succ d ihd =>
      intro q' hq'
      have hq'1 : q' ∈ L (i + d + 1) := by simpa [Nat.add_assoc] using hq'
      rcases hL_pred (i + d) q' hq'1 with ⟨qmid, hqmid, hacc_mid⟩
      rcases ihd (by omega) qmid hqmid with ⟨q, hq, _, f, hfi, hfd, hfstep⟩
      refine ⟨q, hq, by omega, fun m => if m ≤ i + d then f m else q',
        by simp [hfi], by simp, fun m hm1 hm2 => ?_⟩
      by_cases heq : m = i + d
      · subst heq
        simp only [le_refl, ↓reduceIte, Nat.not_le.mpr (Nat.lt_succ_self _), hfd]
        exact ⟨hqmid, hacc_mid⟩
      · have hlt : m < i + d := by omega
        simp only [le_of_lt hlt, ↓reduceIte, show m + 1 ≤ i + d by omega]
        exact hfstep m hm1 hlt
  let Live (i : ℕ) (q : Fin n) : Prop :=
    q ∈ L i ∧ ∀ j ≥ i, ∃ q' ∈ L j, ChainAcc i q j q'
  have hLive0 : ∃ q₀ ∈ L 0, Live 0 q₀ := by
    have hpick : ∀ j : ℕ, ∃ q ∈ L 0, ∃ q' ∈ L j, ChainAcc 0 q j q' := by
      intro j
      rcases hL_ne j with ⟨q', hq'⟩
      rcases hChain_back 0 j (Nat.zero_le j) q' hq' with ⟨q, hq, hch⟩
      exact ⟨q, hq, q', hq', hch⟩
    choose g hg_in hg_ex using hpick
    rcases exists_inf_mem_finset g hg_in with ⟨q₀, hq₀, hq₀_inf⟩
    refine ⟨q₀, hq₀, hq₀, fun j _ => ?_⟩
    rcases hq₀_inf j with ⟨j', hj', hgj'⟩
    rcases hg_ex j' with ⟨q'', hq'', _, f, hf0, hfj', hfstep⟩
    rw [hgj'] at hf0
    have hfj_mem : f j ∈ L j := by
      rcases eq_or_lt_of_le hj' with rfl | hlt
      · rwa [hfj']
      · exact (hfstep j (Nat.zero_le j) hlt).1
    exact ⟨f j, hfj_mem, Nat.zero_le j, f, hf0, rfl,
      fun m hm1 hm2 => hfstep m hm1 (lt_of_lt_of_le hm2 hj')⟩
  have hLive_step : ∀ i q, Live i q →
      ∃ q₁ ∈ L (i + 1), Live (i + 1) q₁ ∧ HasAccSeg B w (Gtime i) q (Gtime (i + 1)) q₁ := by
    intro i q ⟨_, hlive⟩
    have hpick : ∀ j ≥ i + 1, ∃ q₁ ∈ L (i + 1),
        HasAccSeg B w (Gtime i) q (Gtime (i + 1)) q₁ ∧
          ∃ q' ∈ L j, ChainAcc (i + 1) q₁ j q' := by
      intro j hj
      rcases hlive j (by omega) with ⟨q', hq', _, f, hfi, hfj, hfstep⟩
      have hi1_mem : f (i + 1) ∈ L (i + 1) := by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · rwa [hfj]
        · exact (hfstep (i + 1) (by omega) hlt).1
      refine ⟨f (i + 1), hi1_mem, hfi ▸ (hfstep i le_rfl (by omega)).2, q', hq', hj, f, rfl, hfj,
        fun m hm1 hm2 => hfstep m (by omega) hm2⟩
    choose g hg_in hg_acc hg_ex using fun k : ℕ => hpick (i + 1 + k) (by omega)
    rcases exists_inf_mem_finset g hg_in with ⟨q₁, hq₁, hq₁_inf⟩
    rcases hq₁_inf 0 with ⟨k₀, _, hgk₀⟩
    refine ⟨q₁, hq₁, ⟨hq₁, fun j hj => ?_⟩, hgk₀ ▸ hg_acc k₀⟩
    rcases hq₁_inf (j - (i + 1)) with ⟨k, hk, hgk⟩
    rcases hg_ex k with ⟨q'', hq'', _, f, hfi1, hfk, hfstep⟩
    rw [hgk] at hfi1
    have hj_le : j ≤ i + 1 + k := by omega
    have hfj_mem : f j ∈ L j := by
      rcases eq_or_lt_of_le hj_le with rfl | hlt
      · rwa [hfk]
      · exact (hfstep j hj hlt).1
    exact ⟨f j, hfj_mem, hj, f, hfi1, rfl,
      fun m hm1 hm2 => hfstep m hm1 (lt_of_lt_of_le hm2 hj_le)⟩
  let Qseq : (i : ℕ) → {q : Fin n // Live i q} :=
    Nat.rec ⟨hLive0.choose, hLive0.choose_spec.2⟩ fun i prev =>
      ⟨(hLive_step i prev.1 prev.2).choose, (hLive_step i prev.1 prev.2).choose_spec.2.1⟩
  have hQseq_acc : ∀ i, HasAccSeg B w (Gtime i) (Qseq i).1 (Gtime (i + 1)) (Qseq (i + 1)).1 :=
    fun i => (hLive_step i (Qseq i).1 (Qseq i).2).choose_spec.2.2
  have hpref : ∃ q₀ ∈ B.init, HasSeg B w 0 q₀ (Gtime 0) (Qseq 0).1 := by
    have hg0 : Gtime 0 ≥ N + 1 := hGtime_ge 0
    rcases hnodeAt_spec (Gtime 0) (by omega) with ⟨T0, hT0, hu0⟩
    have hval := (run (Gtime 0)).valid; rw [hT0] at hval
    have hsub_root := findNode_label_subset_of_localValid v (isSafraTreeB_eq_true_iff.mp hval).2 hu0
    exact reachable_of_mem_root_label B w (Gtime 0) T0 hT0 (Qseq 0).1 (hsub_root (Qseq 0).2.1)
  rcases hpref with ⟨q₀, hq₀_init, r0, hr0_0, hr0_end, hr0_run⟩
  choose rSeg hrSeg_start hrSeg_end hrSeg_run hrSeg_acc using hQseq_acc
  have hGtime_unbounded : ∀ t, ∃ i, t < Gtime i := by
    have hge : ∀ i, i ≤ Gtime i := by
      intro i; induction i with
      | zero => exact Nat.zero_le _
      | succ i ih => have := (hGtime_step i).1; omega
    intro t; exact ⟨t + 1, by have := hge (t + 1); omega⟩
  let idxOf (t : ℕ) : ℕ :=
    @Nat.find (fun i => t < Gtime i) (fun i => Nat.decLt t (Gtime i)) (hGtime_unbounded t)
  let ρ : ℕ → Fin n := fun (t : ℕ) =>
    @ite (Fin n) (t < Gtime 0) (Nat.decLt t (Gtime 0)) (r0 t) (rSeg (idxOf t - 1) t)
  have hidx_spec : ∀ t, t < Gtime (idxOf t) := fun t =>
    @Nat.find_spec (fun i => t < Gtime i) (fun i => Nat.decLt t (Gtime i)) (hGtime_unbounded t)
  have hidx_min : ∀ t j, j < idxOf t → ¬ t < Gtime j := fun t j hj =>
    @Nat.find_min (fun i => t < Gtime i) (fun i => Nat.decLt t (Gtime i)) (hGtime_unbounded t) j hj
  have hidx_min' : ∀ t j, t < Gtime j → idxOf t ≤ j := fun t j hj =>
    @Nat.find_min' (fun i => t < Gtime i) (fun i => Nat.decLt t (Gtime i)) (hGtime_unbounded t) j hj
  have hidx_pos : ∀ t, Gtime 0 ≤ t → 0 < idxOf t := by
    intro t ht; by_contra h0
    have h0' : idxOf t = 0 := by omega
    have hspec : t < Gtime (idxOf t) := hidx_spec t
    rw [h0'] at hspec; omega
  have hidx_bounds : ∀ t, Gtime 0 ≤ t → Gtime (idxOf t - 1) ≤ t ∧ t < Gtime (idxOf t) := by
    intro t ht
    have hspec : t < Gtime (idxOf t) := hidx_spec t
    have hpos := hidx_pos t ht
    have hmin : ¬ t < Gtime (idxOf t - 1) := hidx_min t (idxOf t - 1) (by omega)
    exact ⟨by omega, hspec⟩
  have hidx_unique : ∀ t i, Gtime i ≤ t → t < Gtime (i + 1) → idxOf t = i + 1 := by
    intro t i h1 h2
    have hle : idxOf t ≤ i + 1 := hidx_min' t (i + 1) h2
    have hgt : i < idxOf t := by
      by_contra hle'
      have hspec : t < Gtime (idxOf t) := hidx_spec t
      have hmono := hGtime_mono (idxOf t) i (by omega)
      omega
    omega
  have hρ_at_G : ∀ i, ρ (Gtime i) = (Qseq i).1 := by
    intro i
    have hge0 : Gtime 0 ≤ Gtime i := hGtime_mono 0 i (Nat.zero_le i)
    dsimp only [ρ]; simp only [not_lt_of_ge hge0, ↓reduceIte]
    rw [hidx_unique (Gtime i) i le_rfl (hGtime_step i).1, Nat.add_sub_cancel]
    exact hrSeg_start i
  have hρ_on_seg : ∀ i t, Gtime i ≤ t → t ≤ Gtime (i + 1) → ρ t = rSeg i t := by
    intro i t h1 h2
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rw [hρ_at_G (i + 1), hrSeg_end i]
    · have hge0 : Gtime 0 ≤ t := le_trans (hGtime_mono 0 i (Nat.zero_le i)) h1
      dsimp only [ρ]; simp only [not_lt_of_ge hge0, ↓reduceIte]
      rw [hidx_unique t i h1 hlt, Nat.add_sub_cancel]
  refine ⟨ρ, ⟨?_, fun t => ?_⟩, fun K => ?_⟩
  · have hpos0 : 0 < Gtime 0 := by have := hGtime_ge 0; omega
    dsimp only [ρ]; simp only [hpos0, ↓reduceIte, hr0_0]; exact hq₀_init
  · rcases lt_or_ge (t + 1) (Gtime 0) with ht | ht
    · dsimp only [ρ]; simp only [show t < Gtime 0 by omega, ht, ↓reduceIte]
      exact hr0_run t (Nat.zero_le t) (by omega)
    · rcases lt_or_ge t (Gtime 0) with ht' | ht'
      · have heq : t + 1 = Gtime 0 := by omega
        have h1 : ρ (t + 1) = r0 (t + 1) := by rw [heq, hρ_at_G 0, ← hr0_end]
        rw [h1]; dsimp only [ρ]; simp only [ht', ↓reduceIte]
        exact hr0_run t (Nat.zero_le t) ht'
      · rcases hidx_bounds t ht' with ⟨hb1, hb2⟩
        let i := idxOf t - 1
        have hi1 : i + 1 = idxOf t := by have := hidx_pos t ht'; omega
        have hb2' : t < Gtime (i + 1) := hi1 ▸ hb2
        rw [hρ_on_seg i t hb1 (le_of_lt hb2'), hρ_on_seg i (t + 1) (by dsimp only [i]; omega) hb2']
        exact hrSeg_run i t hb1 hb2'
  · rcases hrSeg_acc K with ⟨m, hm1, hm2, hmacc⟩
    have hm_ge : m ≥ K := by
      have hge : K ≤ Gtime K := by
        clear hm1 hm2 hmacc
        induction K with
        | zero => exact Nat.zero_le _
        | succ k ih => have := (hGtime_step k).1; omega
      omega
    refine ⟨m, hm_ge, ?_⟩
    dsimp only; rw [hρ_on_seg K m (le_of_lt hm1) hm2]; exact hmacc

/-! ### Completeness (`B` accepts `w` → `nbaToDMA B` accepts `w`) -/

/-- Node name `v` appears at depth `d` in raw tree `t`. -/
private def HasDepth {n : ℕ} : RawTree n → Fin (2 * n) → ℕ → Prop
  | .mk nm _ _ _, v, 0 => nm = v
  | .mk _ _ _ cs, v, d + 1 => ∃ c ∈ cs, HasDepth c v d

private theorem HasDepth.lt_size {n : ℕ} {t : RawTree n} {v : Fin (2 * n)} {d : ℕ}
    (h : HasDepth t v d) : d < t.size := by
  induction t using RawTree.ind generalizing d with
  | h nm lbl g cs ih =>
    cases d with
    | zero => rw [RawTree.size_mk]; omega
    | succ d' =>
      rcases h with ⟨c, hc, hcd⟩
      have h1 : d' < c.size := ih c hc hcd
      have hle : c.size ≤ (cs.map RawTree.size).sum := by
        clear ih hcd h1
        induction cs with
        | nil => cases hc
        | cons x xs ihxs =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hc with rfl | hxs
          · omega
          · have := ihxs hxs; omega
      rw [RawTree.size_mk]; omega

private theorem HasDepth.mem_names {n : ℕ} {t : RawTree n} {v : Fin (2 * n)} {d : ℕ}
    (h : HasDepth t v d) : v ∈ t.names := by
  induction t using RawTree.ind generalizing d with
  | h nm lbl g cs ih =>
    cases d with
    | zero => dsimp only [HasDepth] at h; subst h; rw [RawTree.names_mk]; exact List.mem_cons_self
    | succ d' =>
      rcases h with ⟨c, hc, hcd⟩
      rw [RawTree.names_mk]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, ih c hc hcd⟩)

private theorem hasDepth_child_of_findNode {n : ℕ} {t u c : RawTree n} {v : Fin (2 * n)} {d : ℕ}
    (hnd : t.names.Nodup) (hfind : t.findNode v = some u) (hd : HasDepth t v d)
    (hc : c ∈ u.children) :
    HasDepth t c.name (d + 1) ∧ t.findNode c.name = some c := by
  induction t using RawTree.ind generalizing d with
  | h nm lbl g cs ih =>
    have hnd_orig := hnd
    rw [RawTree.findNode_mk] at hfind
    by_cases heq : nm = v
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind
      have hd0 : d = 0 := by
        cases d with
        | zero => rfl
        | succ d' =>
          rcases hd with ⟨a, ha, had⟩
          have hv_a : v ∈ a.names := had.mem_names
          rw [RawTree.names_mk, List.nodup_cons] at hnd
          exact absurd (List.mem_flatMap.mpr ⟨a, ha, heq ▸ hv_a⟩) hnd.1
      subst hd0
      have hc_self : c.findNode c.name = some c := by
        cases c; rw [RawTree.findNode_mk]; simp [RawTree.name_mk]
      refine ⟨⟨c, hc, by cases c; rfl⟩,
        RawTree.findNode_eq_some_of_mem_children hnd_orig hc hc_self⟩
    · simp only [heq, ↓reduceIte] at hfind
      rcases List.exists_of_findSome?_eq_some hfind with ⟨a, ha, hau⟩
      cases d with
      | zero => exact absurd hd heq
      | succ d' =>
        rcases hd with ⟨b, hb, hbd⟩
        rw [RawTree.names_mk, List.nodup_cons] at hnd
        have hv_a : v ∈ a.names := (a.findNode_isSome_iff_mem_names v).mp (by simp [hau])
        have hv_b : v ∈ b.names := hbd.mem_names
        have hab : a = b := by
          by_contra hne_ab
          have hpair := (List.nodup_flatMap.mp hnd.2).2
          clear ih heq hfind hau hbd hc hnd hnd_orig
          induction cs with
          | nil => cases ha
          | cons z zs ihzs =>
            rw [List.pairwise_cons] at hpair
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · exact hne_ab rfl
            · exact hpair.1 b hb' hv_a hv_b
            · exact hpair.1 a ha' hv_b hv_a
            · exact ihzs ha' hb' hpair.2
        subst hab
        have hand : a.names.Nodup := (List.nodup_flatMap.mp hnd.2).1 a ha
        rcases ih a ha hand hau hbd with ⟨hdep, hfc⟩
        exact ⟨⟨a, ha, hdep⟩, RawTree.findNode_eq_some_of_mem_children hnd_orig ha hfc⟩

/-- Any non-increasing sequence of natural numbers eventually stabilizes. -/
private theorem exists_const_of_antitone_nat {f : ℕ → ℕ} (hanti : ∀ k, f (k + 1) ≤ f k) :
    ∃ M, ∀ k ≥ M, f k = f M := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  rcases WellFounded.min_mem wellFounded_lt (Set.range f) hne with ⟨M, hM⟩
  refine ⟨M, fun k hk => ?_⟩
  have hle : f k ≤ f M := by
    have hdiff : k = M + (k - M) := by omega
    rw [hdiff]; generalize k - M = d
    induction d with
    | zero => simp
    | succ d ih => exact le_trans (hanti (M + d)) ih
  have hge : f M ≤ f k := by
    rw [hM]; exact WellFoundedLT.min_le (s := Set.range f) ⟨k, rfl⟩
  exact le_antisymm hle hge

/-- Completeness direction of Safra's theorem: if `B` accepts `w`, then `nbaToDMA B` accepts `w`. -/
private theorem nbaToDMA_complete {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A)
    (hacc : B.Accepts w) : (nbaToDMA B).Accepts w := by
  classical
  rcases hacc with ⟨ρ, ⟨hρ0, hρstep⟩, hρinf⟩
  let M := nbaToDMA B
  let run := M.run w
  let S : Finset (SafraState n) := Finset.univ.filter fun s => OccursInfOften run s
  have hS_iff : ∀ s, s ∈ S ↔ OccursInfOften run s := fun s => by simp [S]
  have hS_fin : ∃ N_S, ∀ k ≥ N_S, run k ∈ S := by
    have hnot : ∀ s : SafraState n, s ∉ S → ∃ N, ∀ k ≥ N, run k ≠ s := by
      intro s hs
      have hno : ¬ OccursInfOften run s := fun h => hs ((hS_iff s).mpr h)
      rw [occursInfOften_iff] at hno; push Not at hno; exact hno
    choose Bnd hBnd using fun s : {s : SafraState n // s ∉ S} => hnot s.1 s.2
    refine ⟨Finset.univ.sup Bnd, fun k hk => ?_⟩
    by_contra hnotS
    exact hBnd ⟨run k, hnotS⟩ k (le_trans (Finset.le_sup (Finset.mem_univ _)) hk) rfl
  rcases hS_fin with ⟨N_S, hN_S⟩
  refine ⟨S, hS_iff, ?_⟩
  by_contra hnot_acc
  have hacc_false : M.acceptsSet S = false := by
    cases hval : M.acceptsSet S with
    | true => exact absurd hval hnot_acc
    | false => rfl
  have hno_green : ∀ v : Fin (2 * n),
      (∃ N, ∀ k ≥ N, hasName (run k) v = true) →
      ∀ k ≥ N_S, isGreenNode (run k) v = false := by
    intro v ⟨Nv, hNv⟩ k hk
    have hall_has : ∀ s ∈ S, hasName s v = true := by
      intro s hs
      rcases (hS_iff s).mp hs Nv with ⟨m, hm, rfl⟩
      exact hNv m hm
    have hnot_green_S : ∀ s ∈ S, isGreenNode s v = false := by
      intro s hs
      by_contra hne
      have htr : isGreenNode s v = true := by cases h1 : isGreenNode s v <;> simp_all
      have htrue : M.acceptsSet S = true :=
        (nbaToDMA_acceptsSet_eq_true_iff B S).mpr ⟨v, ⟨s, hs, htr⟩, hall_has⟩
      rw [htrue] at hacc_false; cases hacc_false
    exact hnot_green_S (run k) (hN_S k hk)
  have hpos : 0 < 2 * n := by have := (ρ 0).isLt; omega
  let rootName : Fin (2 * n) := ⟨0, hpos⟩
  have hroot : ∀ k, ∃ T, (run k).tree = some T ∧ T.name = rootName ∧ ρ k ∈ T.label := by
    intro k
    induction k with
    | zero =>
      have hne : B.init.Nonempty := ⟨ρ 0, hρ0⟩
      refine ⟨.mk rootName B.init false [], safraInit_tree_of_nonempty B hne hpos, rfl, hρ0⟩
    | succ k ih =>
      rcases ih with ⟨T, hT, hnm, hρT⟩
      have hstep_run : (run (k + 1)).tree = safraStepRaw B (w k) T := by
        have h1 := nbaToDMA_run_succ_tree B w k; rw [hT] at h1; exact h1
      have hρ_img : ρ (k + 1) ∈ T.label.biUnion fun q => B.step q (w k) :=
        Finset.mem_biUnion.mpr ⟨ρ k, hρT, hρstep k⟩
      rcases (safraStepRaw_root_spec B (w k) T).1 ⟨ρ (k + 1), hρ_img⟩ with
        ⟨T', hst', hnm', hlbl'⟩
      refine ⟨T', hstep_run.trans hst', hnm'.trans hnm, hlbl' ▸ hρ_img⟩
  have hdepth : ∀ d : ℕ, ∃ (v : Fin (2 * n)) (N : ℕ), ∀ k ≥ N,
      ∃ T u, (run k).tree = some T ∧ T.findNode v = some u ∧
        HasDepth T v d ∧ ρ k ∈ u.label := by
    intro d
    induction d with
    | zero =>
      refine ⟨rootName, 0, fun k _ => ?_⟩
      rcases hroot k with ⟨T, hT, hnm, hρT⟩
      refine ⟨T, T, hT, ?_, ?_, hρT⟩
      · cases T with
        | mk nm lbl g cs =>
          rw [RawTree.name_mk] at hnm
          rw [RawTree.findNode_mk]; simp only [hnm, ↓reduceIte]
      · cases T; exact hnm
    | succ d ihd =>
      rcases ihd with ⟨vd, Nd, hNd⟩
      have hvd_has : ∀ k ≥ Nd, hasName (run k) vd = true := by
        intro k hk
        rcases hNd k hk with ⟨T, u, hT, hu, _, _⟩
        exact hasName_eq_true_iff.mpr ⟨T, u, hT, hu⟩
      have hvd_ng : ∀ k ≥ N_S, isGreenNode (run k) vd = false := hno_green vd ⟨Nd, hvd_has⟩
      let N₁ := max Nd N_S
      have hN₁ : ∀ k ≥ N₁, ∃ T u, (run k).tree = some T ∧ T.findNode vd = some u ∧
          HasDepth T vd d ∧ ρ k ∈ u.label ∧ u.green = false := by
        intro k hk
        rcases hNd k (le_trans (le_max_left _ _) hk) with ⟨T, u, hT, hu, hdep, hρu⟩
        have hng := hvd_ng k (le_trans (le_max_right _ _) hk)
        rw [isGreenNode_eq_of_findNode hT hu] at hng
        exact ⟨T, u, hT, hu, hdep, hρu, hng⟩
      rcases hρinf (N₁ + 1) with ⟨k₁, hk₁, hacc_k₁⟩
      let k₀ := k₁ - 1
      have hk₀_ge : k₀ ≥ N₁ := by omega
      have hk₀_eq : k₀ + 1 = k₁ := by omega
      have hstep_u : ∀ k (_ : k ≥ N₁),
          ∀ {T u T' u'}, (run k).tree = some T → T.findNode vd = some u →
            (run (k + 1)).tree = some T' → T'.findNode vd = some u' →
            (B.acc (ρ (k + 1)) = true → ∃ c' ∈ u'.children, ρ (k + 1) ∈ c'.label) ∧
            (∀ (i : ℕ) (hi : i < u.children.length), ρ k ∈ (u.children[i]).label →
              ∃ (j : ℕ) (hj : j < u'.children.length), j ≤ i ∧ ρ (k + 1) ∈ (u'.children[j]).label ∧
                (j = i → (u'.children[j]).name = (u.children[i]).name)) := by
        intro k hk T u T' u' hT hu hT' hu'
        rcases hN₁ (k + 1) (by omega) with ⟨T₁, u₁, hT₁, hu₁, _, hρu₁, hng₁⟩
        rw [hT'] at hT₁; cases hT₁; rw [hu'] at hu₁; cases hu₁
        have hval := (run k).valid; rw [hT] at hval
        have hstep : safraStepRaw B (w k) T = some T' := by
          have h1 := nbaToDMA_run_succ_tree B w k
          rw [hT] at h1; exact h1.symm.trans hT'
        rcases safraStepRaw_track_node B (w k) hval hstep hu hu' with ⟨_, _, _, h3⟩
        rcases h3 hng₁ with ⟨_, hacc_ch, hidx_ch⟩
        refine ⟨fun hacc_q => hacc_ch (ρ (k + 1)) hρu₁ hacc_q, fun i hi hρi => ?_⟩
        exact hidx_ch i hi (ρ (k + 1)) hρu₁ (Finset.mem_biUnion.mpr ⟨ρ k, hρi, hρstep k⟩)
      have hex_child : ∀ m, ∃ T u i, (run (k₁ + m)).tree = some T ∧ T.findNode vd = some u ∧
          HasDepth T vd d ∧ ∃ hi : i < u.children.length,
            ρ (k₁ + m) ∈ (u.children[i]'hi).label := by
        intro m
        induction m with
        | zero =>
          rcases hN₁ k₀ hk₀_ge with ⟨T0, u0, hT0, hu0, _, _, _⟩
          rcases hN₁ k₁ (by omega) with ⟨T1, u1, hT1, hu1, hdep1, _, _⟩
          have h1 := (hstep_u k₀ hk₀_ge hT0 hu0 (by simpa [hk₀_eq] using hT1) hu1).1
            (by simpa [hk₀_eq] using hacc_k₁)
          rcases h1 with ⟨c', hc', hρc'⟩
          rcases List.getElem_of_mem hc' with ⟨i, hi, rfl⟩
          exact ⟨T1, u1, i, by simpa using hT1, hu1, hdep1, hi, by simpa [hk₀_eq] using hρc'⟩
        | succ m ihm =>
          rcases ihm with ⟨T, u, i, hT, hu, _, hi, hρi⟩
          rcases hN₁ (k₁ + m + 1) (by omega) with ⟨T', u', hT', hu', hdep', _, _⟩
          rcases (hstep_u (k₁ + m) (by omega) hT hu hT' hu').2 i hi hρi with
            ⟨j, hj, _, hρj, _⟩
          exact ⟨T', u', j, by simpa [Nat.add_assoc] using hT', hu', hdep', hj,
            by simpa [Nat.add_assoc] using hρj⟩
      let idx (m : ℕ) : ℕ := (hex_child m).choose_spec.choose_spec.choose
      have hidx_spec : ∀ m, ∃ T u, (run (k₁ + m)).tree = some T ∧ T.findNode vd = some u ∧
          HasDepth T vd d ∧ ∃ hi : idx m < u.children.length,
            ρ (k₁ + m) ∈ (u.children[idx m]'hi).label :=
        fun m => ⟨(hex_child m).choose, (hex_child m).choose_spec.choose,
          (hex_child m).choose_spec.choose_spec.choose_spec⟩
      have hidx_unique : ∀ m {T u} (i : ℕ) (hi : i < u.children.length),
          (run (k₁ + m)).tree = some T → T.findNode vd = some u →
          ρ (k₁ + m) ∈ (u.children[i]'hi).label → i = idx m := by
        intro m T u i hi hT hu hρi
        rcases hidx_spec m with ⟨T', u', hT', hu', _, hi', hρi'⟩
        rw [hT] at hT'; cases hT'; rw [hu] at hu'; cases hu'
        have hval := (run (k₁ + m)).valid; rw [hT] at hval
        have hloc := RawTree.findNode_localValid (isSafraTreeB_eq_true_iff.mp hval).2 hu
        cases u with
        | mk nm lbl g cs =>
          have hpw := (RawTree.localValid_eq_true_iff nm lbl g cs).mp hloc |>.2.1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hd := List.pairwise_iff_getElem.mp hpw i (idx m) hi hi' hlt
            exact Finset.disjoint_left.mp hd hρi hρi'
          · have hd := List.pairwise_iff_getElem.mp hpw (idx m) i hi' hi hgt
            exact Finset.disjoint_left.mp hd hρi' hρi
      have hidx_step : ∀ m, idx (m + 1) ≤ idx m ∧
          (idx (m + 1) = idx m →
            ∀ {T u T' u'} (hi : idx m < u.children.length)
              (hi' : idx (m + 1) < u'.children.length),
              (run (k₁ + m)).tree = some T → T.findNode vd = some u →
              (run (k₁ + (m + 1))).tree = some T' → T'.findNode vd = some u' →
              (u'.children[idx (m + 1)]'hi').name = (u.children[idx m]'hi).name) := by
        intro m
        rcases hidx_spec m with ⟨T, u, hT, hu, _, hi, hρi⟩
        rcases hidx_spec (m + 1) with ⟨T', u', hT', hu', _, hi', _⟩
        have hT'' : (run (k₁ + m + 1)).tree = some T' := by simpa [Nat.add_assoc] using hT'
        rcases (hstep_u (k₁ + m) (by omega) hT hu hT'' hu').2 (idx m) hi hρi with
          ⟨j, hj, hji, hρj, hnm_eq⟩
        have hj_eq : j = idx (m + 1) :=
          hidx_unique (m + 1) j hj hT' hu' (by simpa [Nat.add_assoc] using hρj)
        subst hj_eq
        refine ⟨hji, fun heq T₁ u₁ T₁' u₁' hi₁ hi₁' hT₁ hu₁ hT₁' hu₁' => ?_⟩
        rw [hT] at hT₁; cases hT₁; rw [hu] at hu₁; cases hu₁
        rw [hT'] at hT₁'; cases hT₁'; rw [hu'] at hu₁'; cases hu₁'
        exact hnm_eq heq
      rcases exists_const_of_antitone_nat (fun m => (hidx_step m).1) with ⟨M0, hM0⟩
      rcases hidx_spec M0 with ⟨TM, uM, hTM, huM, _, hiM, _⟩
      let v_next : Fin (2 * n) := (uM.children[idx M0]'hiM).name
      have hstay_name : ∀ r, ∀ {T u} (hi : idx (M0 + r) < u.children.length),
          (run (k₁ + (M0 + r))).tree = some T → T.findNode vd = some u →
          (u.children[idx (M0 + r)]'hi).name = v_next := by
        intro r
        induction r with
        | zero =>
          intro T u hi hT hu
          have hT' : (run (k₁ + M0)).tree = some T := by simpa using hT
          rw [hTM] at hT'; cases hT'; rw [huM] at hu; cases hu; rfl
        | succ r ihr =>
          intro T' u' hi' hT' hu'
          rcases hidx_spec (M0 + r) with ⟨T, u, hT, hu, _, hi, _⟩
          have heq_idx : idx (M0 + r + 1) = idx (M0 + r) := by
            rw [hM0 (M0 + r + 1) (by omega), hM0 (M0 + r) (by omega)]
          have h1 := (hidx_step (M0 + r)).2 heq_idx hi hi' hT hu
            (by simpa [Nat.add_assoc] using hT') hu'
          rw [h1]; exact ihr hi hT hu
      refine ⟨v_next, k₁ + M0, fun k hk => ?_⟩
      let r := k - (k₁ + M0)
      have hk_eq : k₁ + (M0 + r) = k := by omega
      rcases hidx_spec (M0 + r) with ⟨T, u, hT, hu, hdep, hi, hρc⟩
      have hc_nm : (u.children[idx (M0 + r)]'hi).name = v_next := hstay_name r hi hT hu
      have hval := (run (k₁ + (M0 + r))).valid; rw [hT] at hval
      have hndT : T.names.Nodup := (isSafraTreeB_eq_true_iff.mp hval).1
      rcases hasDepth_child_of_findNode hndT hu hdep (List.getElem_mem hi) with ⟨hdep_c, hfc⟩
      rw [hc_nm] at hdep_c hfc
      exact ⟨T, u.children[idx (M0 + r)]'hi, hk_eq ▸ hT, hfc, hdep_c, hk_eq ▸ hρc⟩
  rcases hdepth n with ⟨vn, Nn, hNn⟩
  rcases hNn Nn le_rfl with ⟨T, _, hT, _, hdep, _⟩
  have hval := (run Nn).valid; rw [hT] at hval
  have hsz : T.size ≤ n := T.size_le_n (isSafraTreeB_eq_true_iff.mp hval).2
  have hlt : n < T.size := hdep.lt_size
  omega

public section

/-- **Safra's Determinization Theorem (1988)**: for every nondeterministic Büchi word automaton
`B : NBA A n` and infinite word `w : ℕ → A`, the computable deterministic Muller automaton
`nbaToDMA B` accepts `w` iff `B` accepts `w`. -/
theorem nbaToDMA_accepts_iff {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) :
    (nbaToDMA B).Accepts w ↔ B.Accepts w :=
  ⟨nbaToDMA_sound B w, nbaToDMA_complete B w⟩

end

end Papers.arxiv_2401_06596
