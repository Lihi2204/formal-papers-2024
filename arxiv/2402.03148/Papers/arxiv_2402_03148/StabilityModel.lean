module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Kees van Berkel, "Proof Theory
   and Decision Procedures for Deontic STIT Logics", arXiv:2402.03148 (v2),
   https://arxiv.org/abs/2402.03148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03148.GenTreeBlocking

/-!
# Stability Models and the Truth Lemma

Formalizes stability models (`def:stability-model`), `R^i`-path reachability inside stability
models (`lem:reacability-is-equiv-rel`), model soundness (`lem:stability-model-is-DSn`), and the
truth lemma for repaired stability (`thm:correctness-prove` part (ii)) from Section 5 of Lyon and
van Berkel (`arXiv:2402.03148v2`).

## Main declarations
- `Papers.arxiv_2402_03148.stabilityWorlds`, `stabilitySRel`, `stabilityRel`, `stabilityIdeal`,
  `stabilityVal`: Stability model components.
- `Papers.arxiv_2402_03148.stability_riPath_rel`: `lem:reacability-is-equiv-rel`.
- `Papers.arxiv_2402_03148.stabilityFrame`, `stabilityModel`, `litStabilityFrame`,
  `litStabilityModel`, `repStabilityFrame`, `repStabilityModel`: `lem:stability-model-is-DSn`.
- `Papers.arxiv_2402_03148.stability_truth_lemma`: Truth lemma for `repStabilityModel`.

## Source correspondence
- `proofsearch_new.tex` (`def:stability-model`, `lem:reacability-is-equiv-rel`,
  `lem:stability-model-is-DSn`, `thm:correctness-prove` part (ii), lines 633–760).
-/

namespace Papers.arxiv_2402_03148

public section

/-! ### Stability Model, `lem:reacability-is-equiv-rel`, `lem:stability-model-is-DSn`,
and Truth Lemma (`proofsearch_new.tex:633-760`) -/

/-- World carrier `W^Λ` of a stability model parameterized by an active-unblocked predicate. -/
abbrev stabilityWorlds {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) : Type :=
  { w : ℕ // w ∈ Λ.labels ∧ active w }

theorem stabilityWorlds_finite {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) :
    Finite (stabilityWorlds Λ active) :=
  Finite.of_injective (fun w : stabilityWorlds Λ active ↦ (⟨w.1, w.2.1⟩ : {x // x ∈ Λ.labels}))
    (fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))

/-- Base relation `S^Λ_{[i]}` on `W^Λ` (`def:stability-model`, `proofsearch_new.tex:638`). -/
def stabilitySRel {n : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop) (i : Fin n)
    (w u : stabilityWorlds Λ active) : Prop :=
  (i, w.1, u.1) ∈ Λ.rel ∨ ∃ v : ℕ, (i, w.1, v) ∈ Λ.rel ∧ DirectlyBlockedBy Λ T v u.1

theorem stabilitySRel_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop) (i : Fin n)
    (w u : stabilityWorlds Λ active) :
    stabilitySRel Λ T active i w u ↔
      (i, w.1, u.1) ∈ Λ.rel ∨ ∃ v : ℕ, (i, w.1, v) ∈ Λ.rel ∧ DirectlyBlockedBy Λ T v u.1 := by rfl

/-- Choice equivalence relation `R^Λ_{[i]}` on `W^Λ` (`def:stability-model`,
`proofsearch_new.tex:638`): equivalence closure of `S^Λ_{[i]}` (equal to its Euclidean closure
under `(C_ref)`). -/
def stabilityRel {n : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop) (i : Fin n) :
    stabilityWorlds Λ active → stabilityWorlds Λ active → Prop :=
  Relation.EqvGen (stabilitySRel Λ T active i)

theorem stabilityRel_iff {n : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop) (i : Fin n)
    (w u : stabilityWorlds Λ active) :
    stabilityRel Λ T active i w u ↔ Relation.EqvGen (stabilitySRel Λ T active i) w u := by rfl

/-- Deontic ideality set `I^Λ_{⊗_i}` on `W^Λ` (`def:stability-model`). -/
def stabilityIdeal {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) (i : Fin n) :
    Set (stabilityWorlds Λ active) :=
  { w | (i, w.1) ∈ Λ.ideal }

theorem stabilityIdeal_iff {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) (i : Fin n)
    (w : stabilityWorlds Λ active) :
    w ∈ stabilityIdeal Λ active i ↔ (i, w.1) ∈ Λ.ideal := by rfl

/-- Valuation `V^Λ` on `W^Λ` (`def:stability-model`, `proofsearch_new.tex:642`). -/
def stabilityVal {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) (p : ℕ) :
    Set (stabilityWorlds Λ active) :=
  { w | (w.1, .nvar p) ∈ Λ.gamma }

theorem stabilityVal_iff {n : ℕ} (Λ : Sequent n) (active : ℕ → Prop) (p : ℕ)
    (w : stabilityWorlds Λ active) :
    w ∈ stabilityVal Λ active p ↔ (w.1, .nvar p) ∈ Λ.gamma := by rfl

private theorem rel_symm_of_ref_euc {n : ℕ} {Λ : Sequent n}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) {i : Fin n} {w u : ℕ}
    (h : (i, w, u) ∈ Λ.rel) : (i, u, w) ∈ Λ.rel := by
  rw [satCRef_iff] at href
  rw [satCEuc_iff] at heuc
  have hw : w ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inl ⟨i, u, h⟩)
  have hu : u ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, h⟩))
  exact heuc w hw u hu w hw i h (href w hw i)

private theorem rel_trans_of_ref_euc {n : ℕ} {Λ : Sequent n}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) {i : Fin n} {w u v : ℕ}
    (h₁ : (i, w, u) ∈ Λ.rel) (h₂ : (i, u, v) ∈ Λ.rel) : (i, w, v) ∈ Λ.rel := by
  have hsymm := rel_symm_of_ref_euc href heuc h₁
  rw [satCEuc_iff] at heuc
  have hw : w ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inl ⟨i, u, h₁⟩)
  have hu : u ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, w, h₁⟩))
  have hv : v ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, u, h₂⟩))
  exact heuc u hu w hw v hv i hsymm h₂

private theorem riPath_rel_of_ref_euc {n : ℕ} {Λ : Sequent n}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) {i : Fin n} {w u : ℕ}
    (hw : w ∈ Λ.labels) (h : RiPath Λ.rel i w u) : (i, w, u) ∈ Λ.rel := by
  induction h using riPath_ind with
  | refl => exact (satCRef_iff Λ).mp href w hw i
  | tail _ hstep ih =>
    rcases hstep with h' | h'
    · exact rel_trans_of_ref_euc href heuc ih h'
    · exact rel_trans_of_ref_euc href heuc ih (rel_symm_of_ref_euc href heuc h')

/-- `lem:reacability-is-equiv-rel` (`proofsearch_new.tex:648-653`): under `(C_ref)` and `(C_euc)`,
any `R^i`-path between worlds `w, u ∈ W^Λ` yields `R^Λ_{[i]} w u`. -/
theorem stability_riPath_rel {n : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) {i : Fin n}
    (w u : stabilityWorlds Λ active) (hpath : RiPath Λ.rel i w.1 u.1) :
    stabilityRel Λ T active i w u :=
  Relation.EqvGen.rel _ _ (Or.inl (riPath_rel_of_ref_euc href heuc w.2.1 hpath))

/-- Helper for `(D3)` in `lem:stability-model-is-DSn`: `stabilityRel` preserves `I_{⊗_i}`
membership along arbitrary `EqvGen` paths. -/
theorem stabilityRel_ideal_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) (hd3 : SatCD3 Λ) {i : Fin n}
    {w u : stabilityWorlds Λ active} (hrel : stabilityRel Λ T active i w u) :
    (i, w.1) ∈ Λ.ideal ↔ (i, u.1) ∈ Λ.ideal := by
  rw [satCD3_iff] at hd3
  induction hrel with
  | rel x y hxy =>
    rcases hxy with h | ⟨v, hxv, hdb⟩
    · exact ⟨fun hx ↦ hd3 x.1 x.2.1 y.1 y.2.1 i hx h,
        fun hy ↦ hd3 y.1 y.2.1 x.1 x.2.1 i hy (rel_symm_of_ref_euc href heuc h)⟩
    · rw [directlyBlockedBy_iff] at hdb
      have hv : v ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, x.1, hxv⟩))
      have hxv_iff : (i, x.1) ∈ Λ.ideal ↔ (i, v) ∈ Λ.ideal :=
        ⟨fun hx ↦ hd3 x.1 x.2.1 v hv i hx hxv,
         fun hv' ↦ hd3 v hv x.1 x.2.1 i hv' (rel_symm_of_ref_euc href heuc hxv)⟩
      exact hxv_iff.trans (hdb.2.2.1 i)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Helper for the `⟨i⟩ξ` case of `stability_truth_lemma`: `stabilityRel` preserves membership of
`⟨i⟩ξ` in `Γ` along arbitrary `EqvGen` paths. -/
theorem stabilityRel_agDia_iff {n : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) (hagDia : SatCAgDia Λ) {i : Fin n} {ξ : Formula n}
    {w u : stabilityWorlds Λ active} (hrel : stabilityRel Λ T active i w u) :
    (w.1, .agDia i ξ) ∈ Λ.gamma ↔ (u.1, .agDia i ξ) ∈ Λ.gamma := by
  rw [satCAgDia_iff] at hagDia
  induction hrel with
  | rel x y hxy =>
    rcases hxy with h | ⟨v, hxv, hdb⟩
    · exact ⟨fun hx ↦ (hagDia x.1 x.2.1 y.1 y.2.1 i ξ hx h).2,
        fun hy ↦ (hagDia y.1 y.2.1 x.1 x.2.1 i ξ hy (rel_symm_of_ref_euc href heuc h)).2⟩
    · rw [directlyBlockedBy_iff] at hdb
      have hv : v ∈ Λ.labels := Sequent.mem_labels_iff.mpr (Or.inr (Or.inl ⟨i, x.1, hxv⟩))
      have hxv_iff : (x.1, .agDia i ξ) ∈ Λ.gamma ↔ (v, .agDia i ξ) ∈ Λ.gamma :=
        ⟨fun hx ↦ (hagDia x.1 x.2.1 v hv i ξ hx hxv).2,
         fun hv' ↦ (hagDia v hv x.1 x.2.1 i ξ hv' (rel_symm_of_ref_euc href heuc hxv)).2⟩
      have hvy_iff : (v, .agDia i ξ) ∈ Λ.gamma ↔ (y.1, .agDia i ξ) ∈ Λ.gamma := by
        rw [← Sequent.mem_restrict_iff, hdb.2.2.2, Sequent.mem_restrict_iff]
      exact hxv_iff.trans hvy_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Corollary of `stabilityRel_agDia_iff`: `w : ⟨i⟩ξ ∈ Γ` and `R^Λ_{[i]} w u` imply `u : ξ ∈ Γ`. -/
theorem stabilityRel_agDia_mem {n : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    (href : SatCRef Λ) (heuc : SatCEuc Λ) (hagDia : SatCAgDia Λ) {i : Fin n} {ξ : Formula n}
    {w u : stabilityWorlds Λ active} (hmem : (w.1, .agDia i ξ) ∈ Λ.gamma)
    (hrel : stabilityRel Λ T active i w u) : (u.1, ξ) ∈ Λ.gamma :=
  ((satCAgDia_iff Λ).mp hagDia u.1 u.2.1 u.1 u.2.1 i ξ
    ((stabilityRel_agDia_iff href heuc hagDia hrel).mp hmem)
    ((satCRef_iff Λ).mp href u.1 u.2.1 i)).1

/-- `lem:stability-model-is-DSn` (`proofsearch_new.tex:660-700`, parameterized frame construction):
any active-unblocked predicate satisfying the frame saturation conditions yields a `DS_n^k`-frame
on `stabilityWorlds Λ active`. -/
def stabilityFrame {n k : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop)
    (hne : Nonempty (stabilityWorlds Λ active))
    (href : SatCRef Λ) (heuc : SatCEuc Λ) (hd3 : SatCD3 Λ) (hapc : SatCAPC k Λ)
    (hd2 : ∀ i : Fin n, ∃ w, w ∈ Λ.labels ∧ active w ∧ (i, w) ∈ Λ.ideal)
    (hioa : 0 < n → ∀ w : Fin n → ℕ, (∀ i : Fin n, w i ∈ Λ.labels ∧ active (w i)) →
      ∃ u, u ∈ Λ.labels ∧ active u ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u) :
    DSFrame (stabilityWorlds Λ active) n k where
  nonempty := hne
  rel i := { p | stabilityRel Λ T active i p.1 p.2 }
  ideal i := stabilityIdeal Λ active i
  c1 i := Relation.EqvGen.is_equivalence _
  c2 u := by
    by_cases hn : 0 < n
    · rcases hioa hn (fun i ↦ (u i).1) (fun i ↦ (u i).2) with ⟨v, hv_lab, hv_act, hv_path⟩
      exact ⟨⟨v, hv_lab, hv_act⟩,
        fun i ↦ stability_riPath_rel href heuc (u i) ⟨v, hv_lab, hv_act⟩ (hv_path i)⟩
    · exact ⟨hne.some, fun i ↦ absurd i.isLt (by omega)⟩
  c3 hk i w := by
    rcases (satCAPC_iff k Λ).mp hapc hk i (fun r ↦ (w r).1) (fun r ↦ (w r).2.1) with
      ⟨m, j, hne_mj, hrel⟩
    rcases lt_or_gt_of_ne hne_mj with hlt | hgt
    · exact ⟨m, j, hlt, Relation.EqvGen.rel _ _ (Or.inl hrel)⟩
    · exact ⟨j, m, hgt, Relation.EqvGen.rel _ _ (Or.inl (rel_symm_of_ref_euc href heuc hrel))⟩
  d2 i := by
    rcases hd2 i with ⟨w, hw_lab, hw_act, hw_ideal⟩
    exact ⟨⟨w, hw_lab, hw_act⟩, hw_ideal⟩
  d3 i _ _ hw hrel := (stabilityRel_ideal_iff href heuc hd3 hrel).mp hw

/-- Parameterized stability model `M^Λ` (`def:stability-model`, `lem:stability-model-is-DSn`). -/
def stabilityModel {n k : ℕ} (Λ : Sequent n) (T : GenTree) (active : ℕ → Prop)
    (hne : Nonempty (stabilityWorlds Λ active))
    (href : SatCRef Λ) (heuc : SatCEuc Λ) (hd3 : SatCD3 Λ) (hapc : SatCAPC k Λ)
    (hd2 : ∀ i : Fin n, ∃ w, w ∈ Λ.labels ∧ active w ∧ (i, w) ∈ Λ.ideal)
    (hioa : 0 < n → ∀ w : Fin n → ℕ, (∀ i : Fin n, w i ∈ Λ.labels ∧ active (w i)) →
      ∃ u, u ∈ Λ.labels ∧ active u ∧ ∀ i : Fin n, RiPath Λ.rel i (w i) u) :
    DSModel (stabilityWorlds Λ active) n k where
  frame := stabilityFrame Λ T active hne href heuc hd3 hapc hd2 hioa
  val := stabilityVal Λ active

theorem stabilityModel_rel_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    {hne href heuc hd3 hapc hd2 hioa} (i : Fin n) (w u : stabilityWorlds Λ active) :
    (w, u) ∈ (stabilityModel (k := k) Λ T active hne href heuc hd3 hapc hd2 hioa).frame.rel i ↔
      stabilityRel Λ T active i w u := by rfl

theorem stabilityModel_ideal_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    {hne href heuc hd3 hapc hd2 hioa} (i : Fin n) (w : stabilityWorlds Λ active) :
    w ∈ (stabilityModel (k := k) Λ T active hne href heuc hd3 hapc hd2 hioa).frame.ideal i ↔
      (i, w.1) ∈ Λ.ideal := by rfl

theorem stabilityModel_val_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {active : ℕ → Prop}
    {hne href heuc hd3 hapc hd2 hioa} (p : ℕ) (w : stabilityWorlds Λ active) :
    w ∈ (stabilityModel (k := k) Λ T active hne href heuc hd3 hapc hd2 hioa).val p ↔
      (w.1, .nvar p) ∈ Λ.gamma := by rfl

/-- Literal stability frame (`lem:stability-model-is-DSn`) built from `IsStable` when `T.vertices`
is disjoint from `ioaLabels`. -/
def litStabilityFrame {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    (hstab : IsStable k Λ T ioaLabels) (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (Unblocked Λ T))) :
    DSFrame (stabilityWorlds Λ (Unblocked Λ T)) n k :=
  stabilityFrame Λ T (Unblocked Λ T) hne hstab.ref hstab.euc hstab.d3 hstab.apc
    (fun i ↦
      let ⟨w, hw_lab, hw_unb, hw_id⟩ := (satCD2_iff Λ T).mp hstab.d2 i
      ⟨w, hw_lab, hw_unb, hw_id⟩)
    (fun _ w hw ↦
      let ⟨u, hu_lab, hu_ioa, hu_path⟩ :=
        (ioaTupleSatisfied_iff Λ ioaLabels w).mp
          ((ioaSequentSatisfied_iff Λ ioaLabels).mp hstab.ioa w (fun i ↦ (hw i).1))
      ⟨u, hu_lab, unblocked_of_not_mem_vertices (fun hm ↦ hdisj u hm hu_ioa), hu_path⟩)

/-- Literal stability model built from `IsStable`. -/
def litStabilityModel {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    (hstab : IsStable k Λ T ioaLabels) (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (Unblocked Λ T))) :
    DSModel (stabilityWorlds Λ (Unblocked Λ T)) n k where
  frame := litStabilityFrame hstab hdisj hne
  val := stabilityVal Λ (Unblocked Λ T)

theorem litStabilityModel_rel_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    (hstab : IsStable k Λ T ioaLabels) (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (Unblocked Λ T)))
    (i : Fin n) (w u : stabilityWorlds Λ (Unblocked Λ T)) :
    (w, u) ∈ (litStabilityModel hstab hdisj hne).frame.rel i ↔
      stabilityRel Λ T (Unblocked Λ T) i w u := by rfl

theorem litStabilityModel_ideal_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree}
    {ioaLabels : Finset ℕ} (hstab : IsStable k Λ T ioaLabels)
    (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (Unblocked Λ T)))
    (i : Fin n) (w : stabilityWorlds Λ (Unblocked Λ T)) :
    w ∈ (litStabilityModel hstab hdisj hne).frame.ideal i ↔ (i, w.1) ∈ Λ.ideal := by rfl

theorem litStabilityModel_val_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    (hstab : IsStable k Λ T ioaLabels) (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (Unblocked Λ T)))
    (p : ℕ) (w : stabilityWorlds Λ (Unblocked Λ T)) :
    w ∈ (litStabilityModel hstab hdisj hne).val p ↔ (w.1, .nvar p) ∈ Λ.gamma := by rfl

/-- Repaired stability frame (`lem:stability-model-is-DSn`) built from `IsRepStable`. -/
def repStabilityFrame {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor))) :
    DSFrame (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) n k :=
  stabilityFrame Λ T (IsActiveUnblocked Λ T ioaLabels anchor) hne
    hstab.ref hstab.euc hstab.d3 hstab.apc
    (fun i ↦
      let ⟨w, hw_act, hw_id⟩ := (satCD2Rep_iff Λ T ioaLabels anchor).mp hstab.d2 i
      let hw_act' := (isActiveUnblocked_iff Λ T ioaLabels anchor w).mp hw_act
      ⟨w, hw_act'.1, hw_act, hw_id⟩)
    (fun _ w hw ↦
      let ⟨u, hu_act, hu_path⟩ :=
        (repIoaSatisfied_iff Λ T ioaLabels anchor).mp hstab.ioa w (fun i ↦ (hw i).2)
      let hu_act' := (isActiveUnblocked_iff Λ T ioaLabels anchor u).mp hu_act
      ⟨u, hu_act'.1, hu_act, hu_path⟩)

/-- Repaired stability model built from `IsRepStable`. -/
def repStabilityModel {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor))) :
    DSModel (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) n k where
  frame := repStabilityFrame hstab hne
  val := stabilityVal Λ (IsActiveUnblocked Λ T ioaLabels anchor)

theorem repStabilityModel_rel_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)))
    (i : Fin n) (w u : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) :
    (w, u) ∈ (repStabilityModel hstab hne).frame.rel i ↔
      stabilityRel Λ T (IsActiveUnblocked Λ T ioaLabels anchor) i w u := by rfl

theorem repStabilityModel_ideal_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)))
    (i : Fin n) (w : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) :
    w ∈ (repStabilityModel hstab hne).frame.ideal i ↔ (i, w.1) ∈ Λ.ideal := by rfl

theorem repStabilityModel_val_iff {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)))
    (p : ℕ) (w : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) :
    w ∈ (repStabilityModel hstab hne).val p ↔ (w.1, .nvar p) ∈ Λ.gamma := by rfl

/-- Truth lemma for the repaired stability model (`thm:correctness-prove` part (ii),
`proofsearch_new.tex:719-760`): every formula `(u.1, ψ) ∈ Λ.gamma` at an active unblocked world
`u ∈ W^Λ` is falsified in `repStabilityModel`. -/
theorem stability_truth_lemma {n k : ℕ} {Λ : Sequent n} {T : GenTree} {ioaLabels : Finset ℕ}
    {anchor : ℕ → Fin n → ℕ} (hstab : IsRepStable k Λ T ioaLabels anchor)
    (hdisj : ∀ w ∈ T.vertices, w ∉ ioaLabels)
    (hne : Nonempty (stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)))
    (ψ : Formula n) :
    ∀ u : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor),
      (u.1, ψ) ∈ Λ.gamma → ¬ Satisfies (repStabilityModel hstab hne) u ψ := by
  induction ψ with
  | var p =>
    intro u hu hsat
    rw [satisfies_var, repStabilityModel_val_iff] at hsat
    exact (satCId_iff Λ).mp hstab.id u.1 u.2.1 (.var p) hu
      (by simpa [Formula.neg_var] using hsat)
  | nvar p =>
    intro u hu hsat
    rw [satisfies_nvar, repStabilityModel_val_iff] at hsat
    exact hsat hu
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro u hu hsat
    rw [satisfies_or] at hsat
    have ⟨h₁, h₂⟩ := (satCDis_iff Λ).mp hstab.dis u.1 u.2.1 φ₁ φ₂ hu
    rcases hsat with hsat₁ | hsat₂
    · exact ih₁ u h₁ hsat₁
    · exact ih₂ u h₂ hsat₂
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro u hu hsat
    rw [satisfies_and] at hsat
    rcases (satCCon_iff Λ).mp hstab.con u.1 u.2.1 φ₁ φ₂ hu with h₁ | h₂
    · exact ih₁ u h₁ hsat.1
    · exact ih₂ u h₂ hsat.2
  | box φ ih =>
    intro u hu hsat
    rw [satisfies_box] at hsat
    rcases (satCBoxRep_iff Λ T ioaLabels anchor).mp hstab.box u.1 u.2.1 φ hu with
      ⟨v, hv_act, hv_mem⟩
    have hv_act' := (isActiveUnblocked_iff Λ T ioaLabels anchor v).mp hv_act
    exact ih ⟨v, hv_act'.1, hv_act⟩ hv_mem (hsat ⟨v, hv_act'.1, hv_act⟩)
  | dia φ ih =>
    intro u hu hsat
    rw [satisfies_dia] at hsat
    rcases hsat with ⟨v, hv_sat⟩
    exact ih v ((satCDia_iff Λ).mp hstab.dia u.1 u.2.1 v.1 v.2.1 φ hu) hv_sat
  | agBox i φ ih =>
    intro u hu hsat
    rw [satisfies_agBox] at hsat
    rcases (satCAgBoxRep_iff Λ T ioaLabels anchor).mp hstab.agBox u.1 u.2.2 i φ hu with
      ⟨v, hv_elig, huv, hv_mem⟩
    rw [eligibleAgBoxTarget_iff] at hv_elig
    rcases hv_elig with hv_act | ⟨_, hdir, hv_nind⟩
    · have hv_act' := (isActiveUnblocked_iff Λ T ioaLabels anchor v).mp hv_act
      let v' : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor) := ⟨v, hv_act'.1, hv_act⟩
      have hrel : (u, v') ∈ (repStabilityModel hstab hne).frame.rel i :=
        (repStabilityModel_rel_iff hstab hne i u v').mpr (Relation.EqvGen.rel _ _ (Or.inl huv))
      exact ih v' hv_mem (hsat v' hrel)
    · rcases (directlyBlocked_iff Λ T v).mp hdir with ⟨z, hdb⟩
      have hdb' := (directlyBlockedBy_iff Λ T v z).mp hdb
      have hz_mem : (z, φ) ∈ Λ.gamma := by
        rw [← Sequent.mem_restrict_iff, ← hdb'.2.2.2, Sequent.mem_restrict_iff]; exact hv_mem
      have hz_lab : z ∈ Λ.labels :=
        Sequent.mem_labels_iff.mpr (Or.inr (Or.inr (Or.inr ⟨φ, hz_mem⟩)))
      have hz_nioa : z ∉ ioaLabels := hdisj z (GenTree.properAncestor_mem_left hdb'.1)
      have hz_unb : Unblocked Λ T z :=
        unblocked_of_directlyBlockedBy_of_not_indirectlyBlocked hv_nind hdb
      have hz_act : IsActiveUnblocked Λ T ioaLabels anchor z := by
        rw [isActiveUnblocked_iff]; exact ⟨hz_lab, by simp [hz_nioa, hz_unb]⟩
      let z' : stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor) := ⟨z, hz_lab, hz_act⟩
      have hrel : (u, z') ∈ (repStabilityModel hstab hne).frame.rel i :=
        (repStabilityModel_rel_iff hstab hne i u z').mpr
          (Relation.EqvGen.rel _ _ (Or.inr ⟨v, huv, hdb⟩))
      exact ih z' hz_mem (hsat z' hrel)
  | agDia i φ ih =>
    intro u hu hsat
    rw [satisfies_agDia] at hsat
    rcases hsat with ⟨v, huv, hv_sat⟩
    rw [repStabilityModel_rel_iff] at huv
    exact ih v (stabilityRel_agDia_mem hstab.ref hstab.euc hstab.agDia hu huv) hv_sat
  | ought i φ ih =>
    intro u hu hsat
    rw [satisfies_ought] at hsat
    rcases (satCOiRep_iff Λ T ioaLabels anchor).mp hstab.oi u.1 u.2.1 i φ hu with
      ⟨v, hv_act, hv_ideal, hv_mem⟩
    have hv_act' := (isActiveUnblocked_iff Λ T ioaLabels anchor v).mp hv_act
    have hv_id : (⟨v, hv_act'.1, hv_act⟩ :
        stabilityWorlds Λ (IsActiveUnblocked Λ T ioaLabels anchor)) ∈
        (repStabilityModel hstab hne).frame.ideal i :=
      (repStabilityModel_ideal_iff hstab hne i _).mpr hv_ideal
    exact ih ⟨v, hv_act'.1, hv_act⟩ hv_mem (hsat ⟨v, hv_act'.1, hv_act⟩ hv_id)
  | perm i φ ih =>
    intro u hu hsat
    rw [satisfies_perm] at hsat
    rcases hsat with ⟨v, hv_ideal, hv_sat⟩
    rw [repStabilityModel_ideal_iff] at hv_ideal
    exact ih v ((satCODi_iff Λ).mp hstab.odi u.1 u.2.1 v.1 v.2.1 i φ hu hv_ideal) hv_sat

end

end Papers.arxiv_2402_03148
