module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10738.GluedSumProperties
public import PaperLib.Order.Lattice.Semimodular.ModularEquivalence
public import PaperLib.Order.Lattice.NDistributive
public import PaperLib.Order.Semilattice.Breadth

import Mathlib.Tactic.FinCases

/-!
# Section 3: Transfer of Lattice-Theoretical Properties

Formalizes Section 3 of Christian Herrmann, *S-Glued sums of lattices* (`arXiv:2409.10738`,
translated by Dale R. Worley), together with the proof-step counterexample for Theorem 3.3 and
the finite-length confirmation of Translator's Note 1, using standard Lean axioms:

- **Lemma 3.1 (`SGluedSystem.exists_mem_carrier_of_atoms_covBy`)**: any subset $U \subseteq L$
  with smallest element $u$ and largest element $v$ whose atoms $A$ satisfy $u \prec a$ and
  $\sup_{[u, v]} A = v$ lies inside a single fiber $L_x$ with $[u, v]$ and matching operations.
- **Theorem 3.2 & Translator's Note 1 (`SGluedSystem.isUpperModularLattice_total`,
  `SGluedSystem.isLowerModularLattice_total`, `SGluedSystem.isModularLattice_total_of_semimodular`,
  `SGluedSystem.isModularLattice_total`,
  `SGluedSystem.finiteDimensionalOrder_total_of_isUpperModularLattice`,
  `SGluedSystem.finiteDimensionalOrder_total_of_isLowerModularLattice`,
  `SGluedSystem.finiteDimensionalOrder_total_of_isModularLattice`,
  `SGluedSystem.isCatenary_total_of_isUpperModularLattice`)**: transfer of semimodularity,
  modularity, finite length (Translator's Note 1), and Jordan–Dedekind catenarity.
- **Theorem 3.3 (`SGluedSystem.hasBreadthLe_total`,
  `SGluedSystem.isUpperModularLattice_and_hasBreadthLe_total`,
  `sevenSemimodular_theorem3_3_proof_counterexample`)**: transfer of breadth $\le n$ via Lemma 3.1,
  and disproof in `Order.SevenSemimodular` of the p. 8 (lines 690–695) induction step.
- **Theorem 3.4 (`SGluedSystem.isNDistributive_total`)**: transfer of $n$-distributivity ($n = 0$
  via connectedness and (3); $n = k + 1$ via Huhn frame lifting and Lemma 3.1).

## Source correspondence & notes

- `Herr1973a-en.v3.tex`, Section 3 (pp. 7–9) and Translator's Note 1 (p. 21).
- In `Herr1973a-en.v3.tex` p. 8 (lines 690–695), the Theorem 3.3 proof claims $u \prec a < a_0$
  and $a \not\le b_0$ imply $a_0 \not\le a + b_0$ and yield a $\mathbf{2}^m$ sub-meet-semilattice;
  `sevenSemimodular_theorem3_3_proof_counterexample` refutes both in `Order.SevenSemimodular`. See
  `Papers/arxiv-2409.10738/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2409_10738

open scoped SGluedSystem

private lemma exists_covBy_series_of_wf {P : Type*} [PartialOrder P]
    [WellFoundedLT P] [WellFoundedGT P] {a b : P} (hab : a ≤ b) :
    ∃ s : RelSeries {(x, y) : P × P | x ⋖ y}, s.head = a ∧ s.last = b := by
  suffices h : ∀ a : P, a ≤ b →
      ∃ s : RelSeries {(x, y) : P × P | x ⋖ y}, s.head = a ∧ s.last = b from h a hab
  intro a; induction a using (wellFounded_gt : WellFounded (· > · : P → P → Prop)).induction with
  | h a ih =>
    intro hab'; rcases eq_or_lt_of_le hab' with rfl | hlt
    · exact ⟨RelSeries.singleton _ a, rfl, rfl⟩
    · obtain ⟨c, hac, hcb⟩ := _root_.exists_covBy_le_of_lt hlt
      obtain ⟨s, hs_head, hs_last⟩ := ih c hac.lt hcb
      exact ⟨s.cons a (by rw [hs_head]; exact hac), rfl, by simpa using hs_last⟩

open scoped Set.Icc in
private lemma isModularLattice_of_semimodular_of_wf {L : Type*} [Lattice L]
    [IsUpperModularLattice L] [IsLowerModularLattice L] [WellFoundedLT L] [WellFoundedGT L] :
    IsModularLattice L := by
  refine ⟨fun {x} y {z} hxz ↦ ?_⟩
  let a : L := (x ⊓ y) ⊓ z; let b : L := (x ⊔ y) ⊔ z
  have : Fact (a ≤ b) := ⟨(inf_le_right : a ≤ z).trans le_sup_right⟩
  obtain ⟨s, hs_head, hs_last⟩ :=
    exists_covBy_series_of_wf (a := (⊥ : Set.Icc a b)) (b := ⊤) bot_le
  have : FiniteDimensionalOrder (Set.Icc a b) :=
    _root_.IsUpperModularLattice.finiteDimensionalOrder_of_covBySeries s hs_head hs_last
  have : IsModularLattice (Set.Icc a b) :=
    _root_.Order.isModularLattice_iff_semimodular.mpr ⟨inferInstance, inferInstance⟩
  exact sup_inf_le_assoc_of_le
    (x := (⟨x, inf_le_left.trans inf_le_left, le_sup_left.trans le_sup_left⟩ : Set.Icc a b))
    (⟨y, inf_le_left.trans inf_le_right, le_sup_right.trans le_sup_left⟩ : Set.Icc a b)
    (z := ⟨z, inf_le_right, le_sup_right⟩) hxz

private lemma orderIso_covBy_iff {L₁ L₂ : Type*} [Preorder L₁] [Preorder L₂]
    (e : L₁ ≃o L₂) {x y : L₁} : e x ⋖ e y ↔ x ⋖ y :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.1, fun _ h1 h2 ↦ h.2 (e.lt_iff_lt.mpr h1) (e.lt_iff_lt.mpr h2)⟩,
   fun h ↦ ⟨e.lt_iff_lt.mpr h.1, fun _ h1 h2 ↦
     h.2 (e.lt_symm_apply.mpr h1) (e.symm_apply_lt.mpr h2)⟩⟩

private lemma isUpperModularLattice_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) [IsUpperModularLattice L₂] : IsUpperModularLattice L₁ :=
  ⟨fun {x y} hxy ↦ (orderIso_covBy_iff e).mp <| by
    rw [map_sup]
    exact covBy_sup_of_inf_covBy_left <| by
      rw [← map_inf]; exact (orderIso_covBy_iff e).mpr hxy⟩

private lemma isLowerModularLattice_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) [IsLowerModularLattice L₂] : IsLowerModularLattice L₁ :=
  ⟨fun {x y} hxy ↦ (orderIso_covBy_iff e).mp <| by
    rw [map_inf]
    exact inf_covBy_of_covBy_sup_left <| by rw [← map_sup]; exact (orderIso_covBy_iff e).mpr hxy⟩

namespace SGluedSystem

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

/-- **Lemma 3.1**: let $U \subseteq L$ have smallest element $u$ and largest element $v$. If all
atoms $A = \{a \in U \mid u < a \land \neg \exists b \in U,\, u < b < a\}$ of $U$ satisfy
$u \prec a$ in $L$ and $\sup_{[u, v]} A = v$ (`IsLUB (insert u A) v`, covering empty and possibly
infinite $A$), then $[u, v] \subseteq L_x$ for some $x \in S$, with matching order and lattice
operations on $U$. -/
theorem exists_mem_carrier_of_atoms_covBy
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (U : Set sys.Total) {u v : sys.Total} (hu : IsLeast U u) (hv : IsGreatest U v)
    (hcov : ∀ a ∈ {a ∈ U | u < a ∧ ∀ b ∈ U, u < b → ¬ b < a}, u ⋖ a)
    (hlub : IsLUB (insert u {a ∈ U | u < a ∧ ∀ b ∈ U, u < b → ¬ b < a}) v) :
    ∃ x : S,
      Set.Icc u v ⊆ {c : sys.Total | c.1 ∈ sys.carrier x} ∧
      (∀ c ∈ U, c.1 ∈ sys.carrier x) ∧
      (∀ (a b : sys.Total), a ∈ U → b ∈ U →
        ∀ (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x),
          (a ≤ b ↔ sys.fiberLe x a.1 b.1) ∧
          a ⊔ b = sys.supTotal x ha hb ∧
          a ⊓ b = sys.infTotal x ha hb) := by
  classical
  suffices h : ∃ x : S, u.1 ∈ sys.carrier x ∧ v.1 ∈ sys.carrier x by
    obtain ⟨x, hux, hvx⟩ := h
    have hIcc : Set.Icc u v ⊆ {c : sys.Total | c.1 ∈ sys.carrier x} := fun c hc ↦
      (sys.mem_and_fiberLe_of_sumLe_of_sumLe hc.1 hc.2 hux hvx).1
    exact ⟨x, hIcc, fun c hcU ↦ hIcc ⟨hu.2 hcU, hv.2 hcU⟩, fun a b _ _ ha hb ↦
      ⟨sys.le_total_iff_fiberLe ha hb, sys.sup_eq_supTotal_of_mem x ha hb,
        sys.inf_eq_infTotal_of_mem x ha hb⟩⟩
  let A : Set sys.Total := {a ∈ U | u < a ∧ ∀ b ∈ U, u < b → ¬ b < a}
  by_cases hAne : A.Nonempty
  · let f : A → S := fun a ↦ (sys.covBy_total_iff.mp (hcov a.1 a.2)).choose
    have hf_cov : ∀ a : A, sys.fiberCovBy (f a) u.1 a.1.1 :=
      fun a ↦ (sys.covBy_total_iff.mp (hcov a.1 a.2)).choose_spec
    let J : Set S := {s : S | ∃ (T : Finset A) (hT : T.Nonempty), T.sup' hT f = s}
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨x, ⟨T, hT, rfl⟩, hx_max⟩ := (wellFoundedGT_of_finiteDimensionalOrder S).has_min J
      ⟨f ⟨a₀, ha₀⟩, {⟨a₀, ha₀⟩}, Finset.singleton_nonempty _, by simp⟩
    have hf_le_x : ∀ a : A, f a ≤ T.sup' hT f := fun a ↦ sup_eq_right.mp <|
      (eq_of_le_of_not_lt le_sup_right <|
        hx_max _ ⟨insert a T, Finset.insert_nonempty a T, by rw [Finset.sup'_insert hT]⟩).symm
    have hux : u.1 ∈ sys.carrier (T.sup' hT f) := Finset.sup'_induction hT f
      (fun s hs t ht ↦ (sys.glued_inter_subset s t ⟨hs, ht⟩).2)
      (fun a _ ↦ sys.fiberCovBy_mem_left (hf_cov a))
    have ha_x : ∀ a ∈ A, a.1 ∈ sys.carrier (T.sup' hT f) := fun a ha ↦ by
      let a' : A := ⟨a, ha⟩
      have hua : sys.fiberLe (f a') u.1 a.1 := sys.fiberLe_of_subtype_le
        (sys.fiberCovBy_mem_left (hf_cov a')) (sys.fiberCovBy_mem_right (hf_cov a'))
        (sys.subtype_covBy_of_fiberCovBy (hf_cov a') _ _).le
      have hsup : sys.fiberLe (f a' ⊔ T.sup' hT f) u.1 a.1 := sys.le_sup_of_mem hua hux
      rw [sup_of_le_right (hf_le_x a')] at hsup; exact sys.fiberLe_mem_right hsup
    let x' := T.sup' hT f; let g : A → sys.carrier x' := fun a ↦ ⟨a.1.1, ha_x a.1 a.2⟩
    let K : Set (sys.carrier x') := {w | ∃ (R : Finset A) (hR : R.Nonempty), R.sup' hR g = w}
    obtain ⟨w₀, ⟨R, hR, rfl⟩, hw₀_max⟩ :=
      (wellFoundedGT_of_finiteDimensionalOrder (sys.carrier x')).has_min K
        ⟨g ⟨a₀, ha₀⟩, {⟨a₀, ha₀⟩}, Finset.singleton_nonempty _, by simp⟩
    have hg_le_w₀ : ∀ a : A, g a ≤ R.sup' hR g := fun a ↦ sup_eq_right.mp <|
      (eq_of_le_of_not_lt le_sup_right <|
        hw₀_max _ ⟨insert a R, Finset.insert_nonempty a R, by rw [Finset.sup'_insert hR]⟩).symm
    let v' : sys.Total := sys.ofFiber x' (R.sup' hR g)
    have hv'_le : v' ≤ v := Finset.sup'_induction (p := fun w ↦ sys.ofFiber x' w ≤ v) hR g
      (fun p hp q hq ↦ (show sys.ofFiber x' (p ⊔ q) = sys.ofFiber x' p ⊔ sys.ofFiber x' q from by
        rw [sys.sup_eq_supTotal_of_mem x' (sys.ofFiber_mem x' p) (sys.ofFiber_mem x' q)]
        exact Subtype.ext (by simp [sys.fiberSup_def])) ▸ sup_le hp hq)
      (fun a _ ↦ (Subtype.ext (sys.ofFiber_coe x' (g a)) :
        sys.ofFiber x' (g a) = a.1) ▸ hv.2 a.2.1)
    have hle_a : ∀ a : A, a.1 ≤ v' := fun a ↦
      (sys.le_total_iff_fiberLe (ha_x a.1 a.2) (sys.ofFiber_mem x' _)).mpr <|
        (sys.ofFiber_coe x' (R.sup' hR g)).symm ▸ sys.fiberLe_of_subtype_le _ _ (hg_le_w₀ a)
    have hv_le : v ≤ v' := hlub.2 fun z hz ↦ hz.elim
      (fun hzu ↦ hzu ▸ (hu.2 ha₀.1).trans (hle_a ⟨a₀, ha₀⟩)) (fun hzA ↦ hle_a ⟨z, hzA⟩)
    exact ⟨x', hux, (le_antisymm hv_le hv'_le) ▸ sys.ofFiber_mem x' (R.sup' hR g)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne; change A = ∅ at hAne
    rw [show {a ∈ U | u < a ∧ ∀ b ∈ U, u < b → ¬ b < a} = ∅ from hAne] at hlub
    obtain ⟨x, hux⟩ := sys.exists_mem_carrier u
    exact ⟨x, hux, (le_antisymm (hlub.2 (by simp)) (hu.2 hv.1)) ▸ hux⟩

private lemma covBy_sup_of_covBy_covBy
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s))
    {a b c : sys.Total} (hab : a ⋖ b) (hac : a ⋖ c) (hbc : b ≠ c) : c ⋖ b ⊔ c := by
  let U : Set sys.Total := {a, b, c, b ⊔ c}
  have hu : IsLeast U a := ⟨by simp [U], by
    rintro z (rfl | rfl | rfl | rfl)
    exacts [le_rfl, hab.le, hac.le, hab.le.trans le_sup_left]⟩
  have hv : IsGreatest U (b ⊔ c) := ⟨by simp [U], by
    rintro z (rfl | rfl | rfl | rfl)
    exacts [hab.le.trans le_sup_left, le_sup_left, le_sup_right, le_rfl]⟩
  have hnot_lt : b < b ⊔ c := lt_of_le_of_ne le_sup_left fun heq ↦ hbc
    ((hab.eq_or_eq hac.le (le_sup_right.trans heq.symm.le)).resolve_left hac.ne.symm).symm
  have hA_sub : ∀ z ∈ {z ∈ U | a < z ∧ ∀ w ∈ U, a < w → ¬ w < z}, z = b ∨ z = c := by
    rintro z ⟨rfl | rfl | rfl | rfl, haz, hmin⟩
    exacts [absurd haz (lt_irrefl _), Or.inl rfl, Or.inr rfl,
      absurd hnot_lt (hmin b (by simp [U]) hab.lt)]
  have hbA : b ∈ {z ∈ U | a < z ∧ ∀ w ∈ U, a < w → ¬ w < z} := ⟨by simp [U], hab.lt, by
    rintro w (rfl | rfl | rfl | rfl) haw hwb
    exacts [absurd haw (lt_irrefl _), absurd hwb (lt_irrefl _), hab.2 haw hwb,
      not_le_of_gt hwb le_sup_left]⟩
  have hcA : c ∈ {z ∈ U | a < z ∧ ∀ w ∈ U, a < w → ¬ w < z} := ⟨by simp [U], hac.lt, by
    rintro w (rfl | rfl | rfl | rfl) haw hwc
    exacts [absurd haw (lt_irrefl _), hac.2 haw hwc, absurd hwc (lt_irrefl _),
      not_le_of_gt hwc le_sup_right]⟩
  obtain ⟨x, _, hxU, hxops⟩ := sys.exists_mem_carrier_of_atoms_covBy U hu hv
    (fun z hz ↦ (hA_sub z hz).elim (· ▸ hab) (· ▸ hac))
    ⟨fun z hz ↦ hz.elim (· ▸ hab.le.trans le_sup_left) fun hzA ↦ hv.2 hzA.1,
     fun w hw ↦ sup_le (hw (Set.mem_insert_of_mem _ hbA)) (hw (Set.mem_insert_of_mem _ hcA))⟩
  have hax := hxU a (by simp [U]); have hbx := hxU b (by simp [U])
  have hcx := hxU c (by simp [U]); have hsupx := hxU (b ⊔ c) (by simp [U])
  have hinf_eq : b ⊓ c = a := (hab.eq_or_eq (le_inf hab.le hac.le) inf_le_left).resolve_right
    fun h ↦ hbc ((hac.eq_or_eq hab.le (inf_eq_left.mp h)).resolve_left hab.ne.symm)
  have hcov_x : (⟨b.1, hbx⟩ : sys.carrier x) ⊓ ⟨c.1, hcx⟩ ⋖ ⟨b.1, hbx⟩ := by
    rw [show (⟨b.1, hbx⟩ : sys.carrier x) ⊓ ⟨c.1, hcx⟩ = ⟨a.1, hax⟩ from Subtype.ext <| by
      rw [← sys.fiberInf_def x hbx hcx, ← sys.infTotal_coe x hbx hcx,
        ← (hxops b c (by simp [U]) (by simp [U]) hbx hcx).2.2, hinf_eq]]
    have h1 : sys.ofFiberOrderEmbedding x ⟨a.1, hax⟩ = a := Subtype.ext (by simp)
    have h2 : sys.ofFiberOrderEmbedding x ⟨b.1, hbx⟩ = b := Subtype.ext (by simp)
    exact ⟨(sys.ofFiberOrderEmbedding x).lt_iff_lt.mp (by simpa [h1, h2] using hab.lt),
      fun _ haz hzb ↦ hab.2 (h1 ▸ (sys.ofFiberOrderEmbedding x).lt_iff_lt.mpr haz)
        (h2 ▸ (sys.ofFiberOrderEmbedding x).lt_iff_lt.mpr hzb)⟩
  let _ := hU x; have hcov_sup := covBy_sup_of_inf_covBy_left hcov_x
  rw [show (⟨b.1, hbx⟩ : sys.carrier x) ⊔ ⟨c.1, hcx⟩ = ⟨(b ⊔ c).1, hsupx⟩ from Subtype.ext <| by
    rw [← sys.fiberSup_def x hbx hcx, ← sys.supTotal_coe x hbx hcx,
      ← (hxops b c (by simp [U]) (by simp [U]) hbx hcx).2.1]] at hcov_sup
  exact sys.covBy_total_iff.mpr ⟨x, sys.fiberCovBy_of_subtype_covBy hcx hsupx hcov_sup⟩

/-- **Theorem 3.2 (upper semimodularity)**: the $S$-glued sum of upper-semimodular finite-length
lattices over a finite-length lattice $S$ is upper-semimodular. -/
theorem isUpperModularLattice_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s)) :
    IsUpperModularLattice sys.Total := by
  have _ := sys.wellFoundedLT_total hfin; refine ⟨fun {b c} hbc ↦ ?_⟩
  suffices hmain : ∀ a b : sys.Total, b ⊓ c = a → a ⋖ b → c ⋖ b ⊔ c from hmain (b ⊓ c) b rfl hbc
  intro a b; revert b
  refine (sys.wellFoundedGT_total hfin).induction
    (motive := fun a ↦ ∀ b, b ⊓ c = a → a ⋖ b → c ⋖ b ⊔ c) a fun a ih b hinf hab ↦ ?_
  rcases eq_or_lt_of_le (hinf ▸ inf_le_right : a ≤ c) with rfl | hlt
  · rwa [sup_of_le_left hab.le]
  · obtain ⟨d, had, hdc⟩ := _root_.exists_covBy_le_of_lt hlt
    have hdcov : d ⋖ b ⊔ d := sys.covBy_sup_of_covBy_covBy hU hab had
      fun heq ↦ hab.ne (hinf.symm.trans (inf_eq_left.mpr (heq ▸ hdc)))
    have hinf' : (b ⊔ d) ⊓ c = d :=
      (hdcov.eq_or_eq (le_inf le_sup_right hdc) inf_le_left).resolve_right fun h ↦
        hab.ne (hinf.symm.trans (inf_eq_left.mpr (le_sup_left.trans (inf_eq_left.mp h))))
    have hres := ih d had.lt (b ⊔ d) hinf' hdcov; rwa [sup_assoc, sup_of_le_right hdc] at hres

/-- **Theorem 3.2 (lower semimodularity)**: the $S$-glued sum of lower-semimodular finite-length
lattices over a finite-length lattice $S$ is lower-semimodular. -/
theorem isLowerModularLattice_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hL : ∀ s : S, IsLowerModularLattice (sys.carrier s)) :
    IsLowerModularLattice sys.Total := by
  have _ := finiteDimensionalOrder_orderDual S
  have hfin_dual := sys.dual_finiteDimensionalOrder hfin
  have hU_dual : ∀ s : Sᵒᵈ, IsUpperModularLattice (sys.dual.carrier s) := fun s ↦ by
    let _ := sys.instFiberLattice (OrderDual.ofDual s); let _ := sys.dual.instFiberLattice s
    let _ := hL (OrderDual.ofDual s)
    let e_s : sys.dual.carrier s ≃o (sys.carrier (OrderDual.ofDual s))ᵒᵈ :=
      { toFun := fun p ↦ OrderDual.toDual ⟨p.1, (sys.dual_carrier s) ▸ p.2⟩
        invFun := fun q ↦
          ⟨(OrderDual.ofDual q).1, (sys.dual_carrier s).symm ▸ (OrderDual.ofDual q).2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ OrderDual.ofDual.injective (Subtype.ext rfl)
        map_rel_iff' := fun {p q} ↦ ⟨fun h ↦ sys.dual.subtype_le_of_fiberLe
            ((sys.dual_fiberLe_iff s).mpr (sys.fiberLe_of_subtype_le _ _ h)) p.2 q.2,
          fun h ↦ sys.subtype_le_of_fiberLe
            ((sys.dual_fiberLe_iff s).mp (sys.dual.fiberLe_of_subtype_le p.2 q.2 h)) _ _⟩ }
    exact isUpperModularLattice_of_orderIso e_s
  let _ : IsUpperModularLattice sys.dual.Total := sys.dual.isUpperModularLattice_total hU_dual
  exact isLowerModularLattice_of_orderIso
    { toFun := fun a ↦ OrderDual.toDual (sys.toDualTotal a)
      invFun := fun b ↦ sys.ofDualTotal (OrderDual.ofDual b)
      left_inv := sys.ofDualTotal_toDualTotal
      right_inv := fun b ↦ congrArg OrderDual.toDual (sys.toDualTotal_ofDualTotal _)
      map_rel_iff' := fun {_ _} ↦ sys.dual_sumLe_iff }

/-- **Theorem 3.2 (modularity from upper and lower semimodularity)**: the $S$-glued sum of
upper- and lower-semimodular finite-length lattices over a finite-length lattice $S$ is modular. -/
theorem isModularLattice_total_of_semimodular
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s))
    (hL : ∀ s : S, IsLowerModularLattice (sys.carrier s)) :
    IsModularLattice sys.Total := by
  have _ := sys.isUpperModularLattice_total hU; have _ := sys.isLowerModularLattice_total hL
  have _ := sys.wellFoundedLT_total hfin; have _ := sys.wellFoundedGT_total hfin
  exact isModularLattice_of_semimodular_of_wf

/-- **Theorem 3.2 (modularity)**: the $S$-glued sum of modular finite-length lattices over a
finite-length lattice $S$ is modular. -/
theorem isModularLattice_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hM : ∀ s : S, IsModularLattice (sys.carrier s)) :
    IsModularLattice sys.Total :=
  sys.isModularLattice_total_of_semimodular
    (fun s ↦ by let _ := hM s; infer_instance) (fun s ↦ by let _ := hM s; infer_instance)

private lemma exists_bot_top_total [FiniteDimensionalOrder S] :
    ∃ botT topT : sys.Total, (∀ a : sys.Total, botT ≤ a) ∧ (∀ a : sys.Total, a ≤ topT) := by
  classical
  obtain ⟨s₀⟩ := LTSeries.nonempty_of_finiteDimensionalOrder S
  obtain ⟨botS, -, hmin⟩ :=
    (wellFoundedLT_of_finiteDimensionalOrder S).has_min Set.univ ⟨s₀, trivial⟩
  obtain ⟨topS, -, hmax⟩ :=
    (wellFoundedGT_of_finiteDimensionalOrder S).has_min Set.univ ⟨s₀, trivial⟩
  refine ⟨sys.botTotal botS, sys.topTotal topS, fun a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨s, has⟩ := sys.exists_mem_carrier a
    exact (sys.botTotal_mono (inf_eq_left.mp (eq_of_le_of_not_lt inf_le_left
      (hmin (botS ⊓ s) trivial)))).trans
      (sys.sumLe_of_fiberLe (sys.botTotal_coe s ▸ sys.fiberBot_fiberLe has))
  · obtain ⟨s, has⟩ := sys.exists_mem_carrier a
    exact le_trans (sys.sumLe_of_fiberLe (sys.topTotal_coe s ▸ sys.fiberLe_fiberTop has))
      (sys.topTotal_mono (sup_eq_left.mp (eq_of_le_of_not_lt le_sup_left
        (hmax (topS ⊔ s) trivial)).symm))

/-- **Translator's Note 1 (upper-semimodular finite length)**: if $S$ and all fibers
`sys.carrier s` are finite-dimensional and every fiber is upper-semimodular, then `sys.Total` is
finite-dimensional. Note that `FiniteDimensionalOrder S` already implies `Nonempty S`. -/
theorem finiteDimensionalOrder_total_of_isUpperModularLattice
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s)) :
    FiniteDimensionalOrder sys.Total := by
  have _ := sys.isUpperModularLattice_total hU
  have _ := sys.wellFoundedLT_total hfin; have _ := sys.wellFoundedGT_total hfin
  obtain ⟨botT, topT, hbotT, htopT⟩ := sys.exists_bot_top_total
  let _ : BoundedOrder sys.Total := { bot := botT, bot_le := hbotT, top := topT, le_top := htopT }
  obtain ⟨s, hs_head, hs_last⟩ := exists_covBy_series_of_wf (bot_le : (⊥ : sys.Total) ≤ ⊤)
  exact _root_.IsUpperModularLattice.finiteDimensionalOrder_of_covBySeries s hs_head hs_last

/-- **Translator's Note 1 (lower-semimodular finite length)**: if $S$ and all fibers
`sys.carrier s` are finite-dimensional and every fiber is lower-semimodular, then `sys.Total` is
finite-dimensional. -/
theorem finiteDimensionalOrder_total_of_isLowerModularLattice
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hL : ∀ s : S, IsLowerModularLattice (sys.carrier s)) :
    FiniteDimensionalOrder sys.Total := by
  have _ := sys.isLowerModularLattice_total hL
  have _ := sys.wellFoundedLT_total hfin; have _ := sys.wellFoundedGT_total hfin
  obtain ⟨botT, topT, hbotT, htopT⟩ := sys.exists_bot_top_total
  let _ : BoundedOrder sys.Total := { bot := botT, bot_le := hbotT, top := topT, le_top := htopT }
  obtain ⟨s, hs_head, hs_last⟩ := exists_covBy_series_of_wf (bot_le : (⊥ : sys.Total) ≤ ⊤)
  exact _root_.IsLowerModularLattice.finiteDimensionalOrder_of_covBySeries s hs_head hs_last

/-- **Translator's Note 1 (modular finite length)**: if $S$ and all fibers `sys.carrier s` are
finite-dimensional and every fiber is modular, then `sys.Total` is finite-dimensional. -/
theorem finiteDimensionalOrder_total_of_isModularLattice
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hM : ∀ s : S, IsModularLattice (sys.carrier s)) :
    FiniteDimensionalOrder sys.Total :=
  sys.finiteDimensionalOrder_total_of_isUpperModularLattice
    (fun s ↦ by let _ := hM s; infer_instance)

/-- **Theorem 3.2 (Jordan–Dedekind chain condition)**: the $S$-glued sum of upper-semimodular
finite-length lattices satisfies `TauCeti.Order.IsCatenary`. -/
theorem isCatenary_total_of_isUpperModularLattice
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s)) :
    TauCeti.Order.IsCatenary sys.Total := by
  have _ := sys.isUpperModularLattice_total hU
  have _ := sys.finiteDimensionalOrder_total_of_isUpperModularLattice hU
  exact PaperLib.IsUpperModularLattice.isCatenary sys.Total

private lemma exists_mem_carrier_Icc_of_boolEmb
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {m : ℕ} (ψ : (Fin (m + 2) → Bool) ↪o sys.Total)
    (hcov : ∀ i : Fin (m + 2), ψ ⊥ ⋖ ψ (_root_.Order.boolAtom i))
    (htop : ψ ⊤ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ψ (_root_.Order.boolAtom i))) :
    ∃ x : S, Set.Icc (ψ ⊥) (ψ ⊤) ⊆ {c : sys.Total | c.1 ∈ sys.carrier x} := by
  let U : Set sys.Total := Set.range ψ
  let A := {c ∈ U | ψ ⊥ < c ∧ ∀ d ∈ U, ψ ⊥ < d → ¬ d < c}
  have hA_eq : ∀ c ∈ A, ∃ i : Fin (m + 2), c = ψ (_root_.Order.boolAtom i) := by
    rintro c ⟨⟨s, rfl⟩, huc, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, s i = true := by
      by_contra! hall
      exact (ψ.lt_iff_lt.mp huc).ne' (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    have hle := ψ.monotone (fun j ↦ by by_cases hji : j = i <;> simp [hji, hi] :
      _root_.Order.boolAtom i ≤ s)
    exact ⟨i, ((eq_or_lt_of_le hle).resolve_right
      (hmin _ ⟨_root_.Order.boolAtom i, rfl⟩ (hcov i).lt)).symm⟩
  have hat_in_A : ∀ i : Fin (m + 2), ψ (_root_.Order.boolAtom i) ∈ A := fun i ↦
    ⟨⟨_root_.Order.boolAtom i, rfl⟩, (hcov i).lt, fun d ⟨s, hs⟩ hud hda ↦ by
      subst hs; have hs1 := ψ.lt_iff_lt.mp hud; have hs2 := ψ.lt_iff_lt.mp hda
      obtain ⟨j, hj⟩ : ∃ j, s j = true := by
        by_contra! hall
        exact hs1.ne' (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
      have hji : j = i := decide_eq_true_eq.mp <| le_antisymm (Bool.le_true _) <| by
        have hle := hs2.le j; rwa [hj, _root_.Order.boolAtom_apply] at hle
      subst hji; exact hs2.not_ge fun r ↦ by by_cases hr : r = j <;> simp [hr, hj]⟩
  obtain ⟨x, hxIcc, _, _⟩ := sys.exists_mem_carrier_of_atoms_covBy U
    ⟨⟨⊥, rfl⟩, fun _ ⟨s, hs⟩ ↦ hs ▸ ψ.monotone bot_le⟩
    ⟨⟨⊤, rfl⟩, fun _ ⟨s, hs⟩ ↦ hs ▸ ψ.monotone le_top⟩
    (fun c hc ↦ (hA_eq c hc).elim fun i hi ↦ hi ▸ hcov i)
    ⟨fun _ hc ↦ hc.elim (· ▸ ψ.monotone bot_le) fun hcA ↦ by
      rcases hcA.1 with ⟨s, rfl⟩; exact ψ.monotone le_top,
     fun w hw ↦ by
      rw [htop]; exact Finset.sup'_le _ _ fun i _ ↦ hw (Set.mem_insert_of_mem _ (hat_in_A i))⟩
  exact ⟨x, hxIcc⟩

/-- For any lattice `L` and `n : ℕ` (including `n = 0`), `_root_.Order.HasBreadthLE L n` holds if
and only if there is no order embedding `(Fin (n + 1) → Bool) ↪o L`. -/
theorem hasBreadthLE_iff_isEmpty_orderEmbedding {L : Type*} [Lattice L] (n : ℕ) :
    _root_.Order.HasBreadthLE L n ↔ IsEmpty ((Fin (n + 1) → Bool) ↪o L) := by
  cases n with
  | zero =>
    rw [_root_.Order.hasBreadthLE_zero_iff, _root_.Order.isEmpty_orderEmbedding_bool_one_iff]
  | succ m =>
    have h1 : _root_.Order.HasBreadthLE L (m + 1) ↔ FirstOrder.Lattice.HasBreadthLe L (m + 1) := by
      rw [_root_.Order.hasBreadthLE_succ_iff, FirstOrder.Lattice.hasBreadthLe_def]
      refine ⟨fun h a S hS ha ↦ ?_, fun h X hX ↦ ?_⟩
      · obtain ⟨Y, hY, hYS, hYc, hYa⟩ := h S hS
        exact ⟨Y, hY, hYS, hYc, hYa.trans ha⟩
      · obtain ⟨T, hT, hTX, hTc, hTa⟩ := h (X.sup' hX id) X hX rfl
        exact ⟨T, hT, hTX, hTc, hTa⟩
    exact h1.trans (FirstOrder.Lattice.hasBreadthLe_iff_isEmpty_orderEmbedding (Nat.succ_pos m))

/-- **Theorem 3.3 (breadth transfer)**: if all fibers `sys.carrier s` have breadth $\le n$, then
`sys.Total` has breadth $\le n$ (`Order.HasBreadthLE`). -/
theorem hasBreadthLe_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {n : ℕ} (hB : ∀ s : S, _root_.Order.HasBreadthLE (sys.carrier s) n) :
    _root_.Order.HasBreadthLE sys.Total n := by
  classical
  cases n with
  | zero =>
    rw [_root_.Order.hasBreadthLE_zero_iff, subsingleton_iff]
    intro a b
    have hsub : ∀ s : S, Subsingleton (sys.carrier s) :=
      fun s ↦ _root_.Order.hasBreadthLE_zero_iff.mp (hB s)
    have _ := sys.wellFoundedLT_total hfin
    have hle_sup : ∀ u v : sys.Total, u ≤ v → u = v := fun u v huv ↦ by
      by_contra hne
      obtain ⟨w, huw, _⟩ := _root_.exists_covBy_le_of_lt (lt_of_le_of_ne huv hne)
      obtain ⟨s, hcov⟩ := sys.covBy_total_iff.mp huw
      exact huw.ne (Subtype.ext (congrArg (Subtype.val : sys.carrier s → α)
        ((hsub s).elim ⟨u.1, sys.fiberCovBy_mem_left hcov⟩ ⟨w.1, sys.fiberCovBy_mem_right hcov⟩)))
    exact (hle_sup a (a ⊔ b) le_sup_left).trans (hle_sup b (a ⊔ b) le_sup_right).symm
  | succ m =>
    rw [hasBreadthLE_iff_isEmpty_orderEmbedding (L := sys.Total) (m + 1)]
    refine ⟨fun φ ↦ ?_⟩
    let b : Fin (m + 2) → sys.Total := fun i ↦ φ (_root_.Order.boolCoatom i)
    let u : sys.Total := Finset.univ.inf' Finset.univ_nonempty b
    let a : Fin (m + 2) → sys.Total :=
      fun i ↦ (Finset.univ.erase i).inf' (_root_.Order.finEraseNonempty i) b
    have hua : ∀ i : Fin (m + 2), u < a i := fun i ↦
      lt_of_le_of_ne (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le b (Finset.mem_univ j))
        fun heq ↦ by
          have h_atom_le : φ (_root_.Order.boolAtom i) ≤ a i :=
            Finset.le_inf' _ _ fun j hj ↦ φ.monotone fun r ↦ by
              by_cases hri : r = i <;> simp [hri, (Finset.mem_erase.mp hj).1.symm]
          have hbool := φ.le_iff_le.mp
            (h_atom_le.trans (heq ▸ show u ≤ b i from Finset.inf'_le b (Finset.mem_univ i))) i
          rw [_root_.Order.boolAtom_self, _root_.Order.boolCoatom_apply] at hbool
          exact Bool.noConfusion (le_antisymm (by simpa using hbool) (Bool.le_true false))
    have _ := sys.wellFoundedLT_total hfin
    let a' : Fin (m + 2) → sys.Total := fun i ↦ (_root_.exists_covBy_le_of_lt (hua i)).choose
    have ha'_cov : ∀ i : Fin (m + 2), u ⋖ a' i :=
      fun i ↦ (_root_.exists_covBy_le_of_lt (hua i)).choose_spec.1
    have ha'_le_b : ∀ i j : Fin (m + 2), i ≠ j → a' i ≤ b j := fun i j hij ↦
      (_root_.exists_covBy_le_of_lt (hua i)).choose_spec.2.trans
        (Finset.inf'_le b (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
    have ha'_not_le_b : ∀ i : Fin (m + 2), ¬ a' i ≤ b i := fun i hle ↦
      not_le_of_gt (ha'_cov i).lt <| Finset.le_inf' _ _ fun j _ ↦
        if hij : i = j then hij ▸ hle else ha'_le_b i j hij
    let Sset : (Fin (m + 2) → Bool) → Finset (Fin (m + 2)) :=
      fun s ↦ Finset.univ.filter fun i ↦ s i = true
    let ψFun : (Fin (m + 2) → Bool) → sys.Total := fun s ↦
      if hs : (Sset s).Nonempty then (Sset s).sup' hs a' else u
    have hψ_le_iff : ∀ s t : Fin (m + 2) → Bool, ψFun s ≤ ψFun t ↔ s ≤ t := fun s t ↦
      ⟨fun hst ↦ by
        by_contra hns
        obtain ⟨i, hsi, hti⟩ : ∃ i, s i = true ∧ t i = false := by
          by_contra! hall; exact hns fun i ↦ by cases hs : s i <;> simp [hs, hall i]
        have hi_mem : i ∈ Sset s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
        have h1 : a' i ≤ ψFun s := by
          dsimp only [ψFun]; split_ifs with hs
          exacts [Finset.le_sup' a' hi_mem, absurd ⟨i, hi_mem⟩ hs]
        have h2 : ψFun t ≤ b i := by
          dsimp only [ψFun]; split_ifs with ht
          · exact Finset.sup'_le ht _ fun j hj ↦ ha'_le_b j i fun hij ↦ by
              subst hij; simp [Sset, hti] at hj
          · exact Finset.inf'_le b (Finset.mem_univ i)
        exact ha'_not_le_b i (h1.trans (hst.trans h2)),
      fun hst ↦ by
        have hsub : Sset s ⊆ Sset t := fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, le_antisymm (Bool.le_true _) ((Finset.mem_filter.mp hi).2 ▸ hst i)⟩
        dsimp only [ψFun]; split_ifs with hs ht1 ht2
        exacts [Finset.sup'_le hs _ fun i hi ↦ Finset.le_sup' a' (hsub hi),
          absurd (hs.mono hsub) ht1,
          (ha'_cov ht2.choose).le.trans (Finset.le_sup' a' ht2.choose_spec), le_rfl]⟩
    let ψ : (Fin (m + 2) → Bool) ↪o sys.Total :=
      { toFun := ψFun
        inj' := fun s t h ↦ le_antisymm ((hψ_le_iff s t).mp h.le) ((hψ_le_iff t s).mp h.ge)
        map_rel_iff' := fun {s t} ↦ hψ_le_iff s t }
    have hψ_bot : ψ ⊥ = u := by
      change ψFun ⊥ = u; dsimp only [ψFun]; split_ifs with h
      exacts [absurd h.choose_spec (by simp [Sset]), rfl]
    have hψ_atom : ∀ i : Fin (m + 2), ψ (_root_.Order.boolAtom i) = a' i := fun i ↦ by
      change ψFun (_root_.Order.boolAtom i) = a' i; dsimp only [ψFun]
      simp [show Sset (_root_.Order.boolAtom i) = {i} by
        ext j; simp [Sset, _root_.Order.boolAtom_apply]]
    have hψ_top : ψ ⊤ =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ψ (_root_.Order.boolAtom i)) :=
      (show ψ ⊤ = Finset.univ.sup' Finset.univ_nonempty a' by
        change ψFun ⊤ = _; dsimp only [ψFun]
        simp [show Sset ⊤ = Finset.univ by ext j; simp [Sset]]).trans <|
          Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ (hψ_atom i).symm
    obtain ⟨x, hxIcc⟩ := sys.exists_mem_carrier_Icc_of_boolEmb ψ
      (fun i ↦ by rw [hψ_bot, hψ_atom i]; exact ha'_cov i) hψ_top
    have hx_mem : ∀ s : Fin (m + 2) → Bool, (ψ s).1 ∈ sys.carrier x :=
      fun s ↦ hxIcc ⟨ψ.monotone bot_le, ψ.monotone le_top⟩
    exact ((hasBreadthLE_iff_isEmpty_orderEmbedding (L := sys.carrier x) (m + 1)).mp
      (hB x)).false
      { toFun := fun s ↦ ⟨(ψ s).1, hx_mem s⟩
        inj' := fun _ _ h ↦ ψ.injective (Subtype.ext (congrArg (Subtype.val : sys.carrier x → α) h))
        map_rel_iff' := fun {s t} ↦
          ⟨fun h ↦ ψ.le_iff_le.mp <|
            (sys.le_total_iff_fiberLe (hx_mem s) (hx_mem t)).mpr (sys.fiberLe_of_subtype_le _ _ h),
           fun h ↦ sys.subtype_le_of_fiberLe
            ((sys.le_total_iff_fiberLe (hx_mem s) (hx_mem t)).mp (ψ.monotone h)) _ _⟩ }

/-- **Theorem 3.3 (semimodular breadth transfer)**: the $S$-glued sum of upper-semimodular
finite-length lattices of breadth $\le n$ is upper-semimodular with breadth $\le n$. -/
theorem isUpperModularLattice_and_hasBreadthLe_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {n : ℕ} (hU : ∀ s : S, IsUpperModularLattice (sys.carrier s))
    (hB : ∀ s : S, _root_.Order.HasBreadthLE (sys.carrier s) n) :
    IsUpperModularLattice sys.Total ∧ _root_.Order.HasBreadthLE sys.Total n :=
  ⟨sys.isUpperModularLattice_total hU, sys.hasBreadthLe_total hB⟩

end SGluedSystem

private def sevenSubFun (s : Fin 2 → Bool) : PaperLib.Order.SevenSemimodular :=
  match s 0, s 1 with
  | false, false => .bot | true, false => .u | false, true => .w | true, true => .top

/-- **Counterexample to Herrmann's Theorem 3.3 proof step** (`Herr1973a-en.v3.tex`, p. 8, lines
690–695): in `Order.SevenSemimodular`, `U = {⊥, u, w, ⊤}` is a meet-subsemilattice isomorphic to
`Fin 2 → Bool`, and `a` satisfies `⊥ ⋖ a < a₀` and `a ≰ b₀`, yet `a₀ ≤ a ⊔ b₀ = ⊤` and no order
embedding `(Fin 2 → Bool) ↪o Order.SevenSemimodular` can map coatoms to `a ⊔ b₀` and `b₁`. -/
theorem sevenSemimodular_theorem3_3_proof_counterexample :
    ∃ (φ : (Fin 2 → Bool) ↪o PaperLib.Order.SevenSemimodular)
      (x : PaperLib.Order.SevenSemimodular),
      IsUpperModularLattice PaperLib.Order.SevenSemimodular ∧
      FiniteDimensionalOrder PaperLib.Order.SevenSemimodular ∧
      (∀ s t : Fin 2 → Bool, φ (s ⊓ t) = φ s ⊓ φ t) ∧
      φ ⊥ ⋖ x ∧ x < φ (_root_.Order.boolAtom 0) ∧ ¬ x ≤ φ (_root_.Order.boolCoatom 0) ∧
      φ (_root_.Order.boolAtom 0) ≤ x ⊔ φ (_root_.Order.boolCoatom 0) ∧
      x ⊔ φ (_root_.Order.boolCoatom 0) = ⊤ ∧
      ¬ ∃ ψ : (Fin 2 → Bool) ↪o PaperLib.Order.SevenSemimodular,
        ψ (_root_.Order.boolCoatom 0) = x ⊔ φ (_root_.Order.boolCoatom 0) ∧
        ψ (_root_.Order.boolCoatom 1) = φ (_root_.Order.boolCoatom 1) := by
  have hrel : ∀ s t : Fin 2 → Bool, sevenSubFun s ≤ sevenSubFun t ↔ s ≤ t := fun s t ↦ by
    rw [show s ≤ t ↔ s 0 ≤ t 0 ∧ s 1 ≤ t 1 from
      ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2]⟩]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases ht0 : t 0 <;> cases ht1 : t 1 <;>
      simp only [sevenSubFun, hs0, hs1, ht0, ht1] <;> decide
  let φ : (Fin 2 → Bool) ↪o PaperLib.Order.SevenSemimodular :=
    { toFun := sevenSubFun
      inj' := fun s t h ↦ le_antisymm ((hrel s t).mp h.le) ((hrel t s).mp h.ge)
      map_rel_iff' := fun {s t} ↦ hrel s t }
  have ha0 : φ (_root_.Order.boolAtom 0) = .u := by change sevenSubFun _ = _; simp [sevenSubFun]
  have hb0 : φ (_root_.Order.boolCoatom 0) = .w := by change sevenSubFun _ = _; simp [sevenSubFun]
  have hb1 : φ (_root_.Order.boolCoatom 1) = .u := by change sevenSubFun _ = _; simp [sevenSubFun]
  have htop_aw : PaperLib.Order.SevenSemimodular.a ⊔ PaperLib.Order.SevenSemimodular.w = ⊤ :=
    PaperLib.Order.SevenSemimodular.sup_def _ _ ▸ rfl
  refine ⟨φ, .a, inferInstance, inferInstance, fun s t ↦ by
    change sevenSubFun (s ⊓ t) = sevenSubFun s ⊓ sevenSubFun t
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases ht0 : t 0 <;> cases ht1 : t 1 <;>
      simp [sevenSubFun, hs0, hs1, ht0, ht1, PaperLib.Order.SevenSemimodular.inf_def,
        PaperLib.Order.SevenSemimodular.infOp],
    ⟨by rw [show φ ⊥ = .bot from rfl]; decide, fun z hz1 hz2 ↦ by
      rw [show φ ⊥ = .bot from rfl] at hz1; cases z <;> revert hz1 hz2 <;> decide⟩,
    by rw [ha0]; decide, by rw [hb0]; decide, by rw [ha0, hb0, htop_aw]; exact le_top,
    by rw [hb0, htop_aw], fun ⟨ψ, h0, h1⟩ ↦ by
      have hle_bool : (true : Bool) ≤ false := by
        simpa [_root_.Order.boolCoatom_apply] using
          ψ.le_iff_le.mp (show ψ (_root_.Order.boolCoatom 1) ≤ ψ (_root_.Order.boolCoatom 0) by
            rw [h0, h1, hb0, htop_aw]; exact le_top) 0
      exact Bool.noConfusion (le_antisymm hle_bool (Bool.le_true false))⟩

namespace SGluedSystem

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

private def shiftSupLatticeHom {L : Type*} [Lattice L] [IsModularLattice L] {m : ℕ}
    (f : LatticeHom (Fin m → Bool) L) (r : Fin m) (x : L)
    (hbot : f ⊥ ≤ x) (hx : x ≤ f (_root_.Order.boolAtom r)) :
    LatticeHom (Fin m → Bool) L where
  toFun s := f s ⊔ x
  map_sup' s t := by rw [map_sup]; ac_rfl
  map_inf' s t := by
    have hx_of_true : ∀ u : Fin m → Bool, u r = true → x ≤ f u := fun u hu ↦
      hx.trans (OrderHomClass.mono f fun j ↦ by by_cases hjr : j = r <;> simp [hjr, hu])
    have hle_coatom : ∀ u : Fin m → Bool, u r = false → u ≤ _root_.Order.boolCoatom r :=
      fun u hu j ↦ by by_cases hjr : j = r <;> simp [hjr, hu]
    cases hsr : s r <;> cases htr : t r
    · let C := f (_root_.Order.boolCoatom r)
      have hCx : C ⊓ x = f ⊥ := le_antisymm ((inf_le_inf_left C hx).trans (by
        rw [← map_inf, show _root_.Order.boolCoatom r ⊓ _root_.Order.boolAtom r = ⊥ from by
          ext j; by_cases hjr : j = r <;> simp [hjr]])) (le_inf (OrderHomClass.mono f bot_le) hbot)
      have hCt : C ⊓ (f t ⊔ x) = f t := by
        rw [inf_comm, sup_inf_assoc_of_le x (OrderHomClass.mono f (hle_coatom t htr)),
          inf_comm x C, hCx, sup_of_le_left (OrderHomClass.mono f bot_le)]
      have hmod := sup_inf_assoc_of_le (f s) (le_sup_right : x ≤ f t ⊔ x)
      rw [sup_comm x (f s)] at hmod
      rw [hmod, ← inf_eq_left.mpr (OrderHomClass.mono f (hle_coatom s hsr)), inf_assoc, hCt,
        map_inf, sup_comm]
    · have hmod := sup_inf_assoc_of_le (f s) (hx_of_true t htr); rw [sup_comm x (f s)] at hmod
      rw [sup_of_le_left (hx_of_true t htr), hmod, ← map_inf, sup_comm]
    · have hmod := sup_inf_assoc_of_le (f t) (hx_of_true s hsr); rw [sup_comm x (f t)] at hmod
      rw [sup_of_le_left (hx_of_true s hsr), inf_comm (f s) (f t ⊔ x), hmod, inf_comm (f t) (f s),
        ← map_inf, sup_comm]
    · rw [sup_of_le_left (hx_of_true s hsr), sup_of_le_left (hx_of_true t htr),
        sup_of_le_left (hx_of_true (s ⊓ t) (by simp [hsr, htr])), map_inf]

private lemma shiftSupLatticeHom_injective {L : Type*} [Lattice L] [IsModularLattice L] {m : ℕ}
    (f : LatticeHom (Fin m → Bool) L) (hf : Function.Injective f) (r : Fin m) (x : L)
    (hbot : f ⊥ ≤ x) (hx_lt : x < f (_root_.Order.boolAtom r)) :
    Function.Injective (shiftSupLatticeHom f r x hbot hx_lt.le) := by
  have hsep : ∀ {s t : Fin m → Bool}, f s ⊔ x = f t ⊔ x →
      (∃ i, s i = true ∧ t i = false) → False := fun {s t} heq ⟨i, hsi, hti⟩ ↦ by
    have hat_s := OrderHomClass.mono f (fun j ↦ by by_cases hji : j = i <;> simp [hji, hsi] :
      _root_.Order.boolAtom i ≤ s)
    have ht_coat := OrderHomClass.mono f (fun j ↦ by by_cases hji : j = i <;> simp [hji, hti] :
      t ≤ _root_.Order.boolCoatom i)
    have hle : f (_root_.Order.boolAtom i) ≤ f (_root_.Order.boolCoatom i) ⊔ x :=
      (hat_s.trans le_sup_left).trans (heq.trans_le (sup_le_sup_right ht_coat x))
    by_cases hir : i = r
    · subst hir
      have hinf_bot : f (_root_.Order.boolCoatom i) ⊓ f (_root_.Order.boolAtom i) = f ⊥ := by
        rw [← map_inf]; congr 1; ext j; by_cases hji : j = i <;> simp [hji]
      have hmod := sup_inf_assoc_of_le (f (_root_.Order.boolCoatom i)) hx_lt.le
      rw [sup_comm x (f (_root_.Order.boolCoatom i)), hinf_bot, sup_comm] at hmod
      exact hx_lt.ne' <| by
        rw [← inf_eq_right.mpr hle, sup_comm (f (_root_.Order.boolCoatom i)) x, hmod,
          sup_of_le_left hbot]
    · have hx_coat : x ≤ f (_root_.Order.boolCoatom i) :=
        hx_lt.le.trans (OrderHomClass.mono f fun j ↦ by by_cases hji : j = i <;> simp [hji, hir])
      have hbot_eq : f (_root_.Order.boolAtom i) = f ⊥ := by
        rw [← inf_eq_left.mpr ((sup_of_le_left hx_coat).subst hle), ← map_inf]
        congr 1; ext j; by_cases hji : j = i <;> simp [hji]
      have heq_bool := congrFun (hf hbot_eq) i; simp at heq_bool
  intro s t heq; by_contra hne
  have hdiff : ∃ i, (s i = true ∧ t i = false) ∨ (s i = false ∧ t i = true) := by
    by_contra! hall; apply hne; ext i
    cases hs : s i <;> cases ht : t i <;> first | rfl | exact absurd ht ((hall i).2 hs) |
      exact absurd ht ((hall i).1 hs)
  rcases hdiff with ⟨i, hst | hts⟩
  exacts [hsep heq ⟨i, hst⟩, hsep heq.symm ⟨i, hts.2, hts.1⟩]

/-- **Theorem 3.4 ($n$-distributivity transfer)**: the $S$-glued sum of $n$-distributive
finite-length lattices over a finite-length lattice $S$ is $n$-distributive. -/
theorem isNDistributive_total
    [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]
    {n : ℕ} (hnd : ∀ s : S, _root_.Order.IsNDistributive (sys.carrier s) n) :
    _root_.Order.IsNDistributive sys.Total n := by
  cases n with
  | zero =>
    rw [_root_.Order.isNDistributive_zero_iff]
    have hsub : ∀ s : S, Subsingleton (sys.carrier s) := fun s ↦
      (_root_.Order.isNDistributive_zero_iff (sys.carrier s)).mp (hnd s)
    have h_eq : ∀ {c : α} {z : S}, c ∈ sys.carrier z → c = (sys.botTotal z).1 :=
      fun {c z} hcz ↦ (congrArg (Subtype.val : sys.carrier z → α)
        (@Subsingleton.elim _ (hsub z) ⟨c, hcz⟩ ⊥)).trans
        ((sys.fiberBot_def z).symm.trans (sys.botTotal_coe z).symm)
    have hbot_const : ∀ {u v : S}, u ≤ v → sys.botTotal u = sys.botTotal v := fun {u v} huv ↦
      covBy_induction_right (P := fun w ↦ sys.botTotal u = sys.botTotal w) rfl
        (fun p q _ hpq _ ih ↦ by
          obtain ⟨w, hwp, hwq⟩ := sys.glued_covBy_nonempty p q hpq
          exact ih.trans (Subtype.ext ((h_eq hwp).symm.trans (h_eq hwq)))) huv
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, hax⟩ := sys.exists_mem_carrier a; obtain ⟨y, hby⟩ := sys.exists_mem_carrier b
    rw [Subtype.ext (h_eq hax), Subtype.ext (h_eq hby),
      hbot_const (le_sup_left : x ≤ x ⊔ y), ← hbot_const (le_sup_right : y ≤ x ⊔ y)]
  | succ k =>
    have hmod_fib : ∀ s : S, IsModularLattice (sys.carrier s) := fun s ↦ (hnd s).isModularLattice
    have _ := sys.isModularLattice_total hmod_fib; have _ := sys.wellFoundedGT_total hfin
    rw [_root_.Order.isNDistributive_iff_not_exists_frame]
    rintro ⟨f, w, hf_inj, hw⟩
    have hw_lt : w < f ⊤ := lt_of_le_of_ne ((hw 0).2 ▸ le_sup_right) fun heq ↦ by
      have h0 : f (_root_.Order.boolAtom 0) = f ⊥ := by
        rw [← (hw 0).1, heq, inf_of_le_left (OrderHomClass.mono f le_top)]
      have hb := congrFun (hf_inj h0) 0; simp at hb
    obtain ⟨w', hw_le, hw'_cov⟩ := _root_.exists_le_covBy_of_lt hw_lt
    have hw'_sup : ∀ i : Fin (k + 2), f (_root_.Order.boolAtom i) ⊔ w' = f ⊤ := fun i ↦
      le_antisymm (sup_le (OrderHomClass.mono f le_top) hw'_cov.le)
        ((hw i).2 ▸ sup_le_sup_left hw_le _)
    have hstep : ∀ r ≤ k + 2, ∃ g : LatticeHom (Fin (k + 2) → Bool) sys.Total,
        Function.Injective g ∧ g ⊤ = f ⊤ ∧ g ⊥ ≤ w' ∧
        (∀ i : Fin (k + 2), g (_root_.Order.boolAtom i) ⊔ w' = f ⊤) ∧
        (∀ i : Fin (k + 2), i.val < r → g (_root_.Order.boolAtom i) ⊓ w' = g ⊥) := by
      intro r hr; induction r with
      | zero => exact ⟨f, hf_inj, rfl, ((hw 0).1 ▸ inf_le_right).trans hw_le, hw'_sup,
        fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ r ih =>
        obtain ⟨g, hg_inj, hg_top, hg_bot, hg_sup, hg_inf⟩ := ih (Nat.le_of_succ_le hr)
        let j : Fin (k + 2) := ⟨r, hr⟩; let x := w' ⊓ g (_root_.Order.boolAtom j)
        have hg_bot_x : g ⊥ ≤ x := le_inf hg_bot (OrderHomClass.mono g bot_le)
        have hx_lt : x < g (_root_.Order.boolAtom j) := inf_le_right.lt_of_ne fun heq ↦
          hw'_cov.ne' <| (hg_sup j).symm.trans (sup_of_le_right (heq ▸ inf_le_left))
        refine ⟨shiftSupLatticeHom g j x hg_bot_x hx_lt.le,
          shiftSupLatticeHom_injective g hg_inj j x hg_bot_x hx_lt,
          by change g ⊤ ⊔ x = f ⊤
             rw [hg_top, sup_of_le_left (hx_lt.le.trans (hg_top ▸ OrderHomClass.mono g le_top))],
          by change g ⊥ ⊔ x ≤ w'; exact sup_le hg_bot inf_le_left,
          fun i ↦ by
            change (g (_root_.Order.boolAtom i) ⊔ x) ⊔ w' = f ⊤
            rw [sup_assoc, sup_of_le_right (inf_le_left : x ≤ w'), hg_sup i],
          fun i hi ↦ by
            change (g (_root_.Order.boolAtom i) ⊔ x) ⊓ w' = g ⊥ ⊔ x
            rw [sup_of_le_right hg_bot_x]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
            · have hmod := sup_inf_assoc_of_le (g (_root_.Order.boolAtom i))
                (inf_le_left : x ≤ w')
              rw [sup_comm x (g (_root_.Order.boolAtom i)), hg_inf i hi_lt, sup_comm] at hmod
              rw [sup_comm (g (_root_.Order.boolAtom i)) x, hmod, sup_of_le_left hg_bot_x]
            · subst hi_eq; rw [sup_of_le_left hx_lt.le, inf_comm]⟩
    obtain ⟨g, hg_inj, hg_top, _, hg_sup, hg_inf⟩ := hstep (k + 2) le_rfl
    have hg_cov : ∀ i : Fin (k + 2), g ⊥ ⋖ g (_root_.Order.boolAtom i) := fun i ↦ by
      have hcov_inf := inf_covBy_of_covBy_sup_left <| show w' ⋖ w' ⊔ g (_root_.Order.boolAtom i) by
        rw [sup_comm, hg_sup i, ← hg_top]; exact hg_top ▸ hw'_cov
      rwa [inf_comm, hg_inf i i.isLt] at hcov_inf
    let ψ : (Fin (k + 2) → Bool) ↪o sys.Total :=
      { toFun := g, inj' := hg_inj, map_rel_iff' := fun {s t} ↦ by
          change g s ≤ g t ↔ s ≤ t
          rw [← sup_eq_right, ← map_sup, hg_inj.eq_iff, sup_eq_right] }
    have hψ_top : ψ ⊤ =
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ψ (_root_.Order.boolAtom i)) := by
      have htop_eq : (⊤ : Fin (k + 2) → Bool) =
          Finset.univ.sup' Finset.univ_nonempty _root_.Order.boolAtom := by
        ext i; have h1 := Finset.le_sup' _root_.Order.boolAtom (Finset.mem_univ i) i
        rw [_root_.Order.boolAtom_self] at h1; exact le_antisymm h1 le_top
      change g ⊤ = _
      rw [htop_eq, _root_.map_finset_sup' g Finset.univ_nonempty _root_.Order.boolAtom]; rfl
    obtain ⟨x, hxIcc⟩ := sys.exists_mem_carrier_Icc_of_boolEmb ψ hg_cov hψ_top
    have hg_mem : ∀ s : Fin (k + 2) → Bool, (g s).1 ∈ sys.carrier x :=
      fun s ↦ hxIcc ⟨OrderHomClass.mono g bot_le, OrderHomClass.mono g le_top⟩
    have hw'_mem : w'.1 ∈ sys.carrier x :=
      hxIcc ⟨(hg_inf 0 (Nat.zero_lt_succ _)).symm ▸ inf_le_right, hg_top ▸ hw'_cov.le⟩
    have hsup_val : ∀ {a b : sys.Total} (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x),
        (⟨a.1, ha⟩ ⊔ ⟨b.1, hb⟩ : sys.carrier x).1 = (a ⊔ b).1 := fun ha hb ↦ by
      rw [← sys.fiberSup_def x ha hb, ← sys.supTotal_coe x ha hb,
        ← sys.sup_eq_supTotal_of_mem x ha hb]
    have hinf_val : ∀ {a b : sys.Total} (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x),
        (⟨a.1, ha⟩ ⊓ ⟨b.1, hb⟩ : sys.carrier x).1 = (a ⊓ b).1 := fun ha hb ↦ by
      rw [← sys.fiberInf_def x ha hb, ← sys.infTotal_coe x ha hb,
        ← sys.inf_eq_infTotal_of_mem x ha hb]
    let gx : LatticeHom (Fin (k + 2) → Bool) (sys.carrier x) :=
      { toFun := fun s ↦ ⟨(g s).1, hg_mem s⟩
        map_sup' := fun s t ↦ Subtype.ext <|
          ((hsup_val _ _).trans (congrArg Subtype.val (map_sup g s t).symm)).symm
        map_inf' := fun s t ↦ Subtype.ext <|
          ((hinf_val _ _).trans (congrArg Subtype.val (map_inf g s t).symm)).symm }
    let _ := hmod_fib x
    exact ((_root_.Order.isNDistributive_iff_not_exists_frame (L := sys.carrier x) (k + 1)).mp
      (hnd x)) ⟨gx, ⟨w'.1, hw'_mem⟩,
        fun s t h ↦ hg_inj (Subtype.ext (congrArg (Subtype.val : sys.carrier x → α) h)),
        fun i ↦ ⟨Subtype.ext <| (hinf_val _ _).trans (congrArg Subtype.val (hg_inf i i.isLt)),
          Subtype.ext <| (hsup_val _ _).trans
            (congrArg Subtype.val ((hg_sup i).trans hg_top.symm))⟩⟩

end SGluedSystem

end Papers.arxiv_2409_10738
