module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12199.GameRecurrence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Independence.InfinitePi

/-!
# Section 7: Diagonal Slices, Stationarity, Symmetries, and Zero-Draw Identities

Diagonal slice laws $\mu_k, \mu'_k$ on $\mathbb{Z}^2$, shift/reflection invariance, one-step
pushforward stationarity under $\widehat{G}_{p,q,r}$ and $\widehat{E}_{r',s'}$, and equivalence
between almost sure absence of draws and $\mu_0(D) = 0$ (`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 3. Section 7: Diagonal Slices, Stationarity, Symmetries, and Zero-Draw Identities -/

private noncomputable def splitFinsetEquiv {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : Finset ι) :
    (Π i, X i) ≃ᵐ (Π i : S, X i.1) × (Π i : {i : ι // i ∉ S}, X i.1) where
  toFun ω := (fun i ↦ ω i.1, fun i ↦ ω i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv ω := by ext i; dsimp; split_ifs <;> rfl
  right_inv p := by ext ⟨i, hi⟩ <;> [simp [hi]; simp [hi]]
  measurable_toFun :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
  measurable_invFun := measurable_pi_iff.2 fun i ↦ by
    by_cases hi : i ∈ S
    · simp only [Equiv.symm_mk, Equiv.coe_fn_mk, dite_eq_left hi]
      exact (measurable_pi_apply (X := fun j : S ↦ X j.1) ⟨i, hi⟩).comp measurable_fst
    · simp only [Equiv.symm_mk, Equiv.coe_fn_mk, dite_eq_right hi]
      exact (measurable_pi_apply (X := fun j : {j // j ∉ S} ↦ X j.1) ⟨i, hi⟩).comp measurable_snd

private lemma infinitePi_map_splitFinset {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset ι) :
    (Measure.infinitePi μ).map (splitFinsetEquiv (X := X) S) =
      (Measure.pi (fun i : S ↦ μ i.1)).prod
        (Measure.infinitePi (fun i : {i // i ∉ S} ↦ μ i.1)) := by
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine (Measure.eq_infinitePi μ fun I t ht ↦ ?_).symm
  have hpre : (splitFinsetEquiv (X := X) S).symm ⁻¹' ((I : Set ι).pi t) =
      (Set.univ.pi (fun i : S ↦ if i.1 ∈ I then t i.1 else Set.univ)) ×ˢ
        (((I.subtype (· ∉ S) : Finset {j // j ∉ S}) : Set {j // j ∉ S}).pi (fun i ↦ t i.1)) := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      forall_const, Finset.mem_subtype, Subtype.forall]
    change (∀ i ∈ I, (if h : i ∈ S then p₁ ⟨i, h⟩ else p₂ ⟨i, h⟩) ∈ t i) ↔ _
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi hni ↦ ?_⟩, fun ⟨h₁, h₂⟩ i hiI ↦ ?_⟩
    · by_cases hiI : i ∈ I
      · simp [hiI]; simpa [hi] using h i hiI
      · simp [hiI]
    · simpa [hi] using h i hni
    · by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceDIte]; simpa [hiI] using h₁ i hiS
      · simp only [hiS, ↓reduceDIte]; exact h₂ i hiS hiI
  rw [Measure.map_apply (splitFinsetEquiv S).symm.measurable
    (MeasurableSet.pi I.countable_toSet fun i _ ↦ ht i), hpre, Measure.prod_prod, Measure.pi_pi,
    Measure.infinitePi_pi _ (fun i _ ↦ ht i.1)]
  have hp1 : (∏ i : S, μ i.1 (if i.1 ∈ I then t i.1 else Set.univ)) =
      ∏ i ∈ I with i ∈ S, μ i (t i) := by
    have hite : ∀ i : S, μ i.1 (if i.1 ∈ I then t i.1 else Set.univ) =
        if i.1 ∈ I then μ i.1 (t i.1) else 1 := fun i ↦ by split_ifs <;> simp [measure_univ]
    simp_rw [hite]
    rw [Finset.univ_eq_attach, Finset.prod_attach S (fun i ↦ if i ∈ I then μ i (t i) else 1),
      ← Finset.prod_filter]
    exact Finset.prod_congr (by ext x; simp [and_comm]) (fun _ _ ↦ rfl)
  have hp2 : (∏ i ∈ I.subtype (· ∉ S), μ i.1 (t i.1)) = ∏ i ∈ I with i ∉ S, μ i (t i) :=
    Finset.prod_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.2 ⟨Finset.mem_subtype.1 hx, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.1 hx).2⟩,
        Finset.mem_subtype.2 (Finset.mem_filter.1 hx).1, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hp1, hp2, Finset.prod_filter_mul_prod_filter_not]

lemma eq_of_pi_singleton {A : Type*} [Nonempty A] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {μ ν : Measure (ℤ → A)} [IsProbabilityMeasure μ]
    (h : ∀ (s : Finset ℤ) (b : ℤ → A),
      μ ((s : Set ℤ).pi (fun x ↦ {b x})) = ν ((s : Set ℤ).pi (fun x ↦ {b x}))) :
    μ = ν := by
  classical
  refine Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℤ ↦ A))
    (fun _ ↦ Set.univ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (Set.iUnion_const Set.univ)
    (fun _ ↦ (mem_measurableCylinders _).2 ⟨∅, Set.univ, MeasurableSet.univ,
      by ext; simp [cylinder]⟩)
    (fun _ ↦ measure_ne_top μ _) fun C hC ↦ ?_
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have hU : @cylinder ℤ (fun _ ↦ A) s S =
      ⋃ a ∈ S.toFinite.toFinset, @cylinder ℤ (fun _ ↦ A) s {a} := by
    ext η; simp [cylinder]
  have hdisj : ∀ a ∈ S.toFinite.toFinset, ∀ b ∈ S.toFinite.toFinset, a ≠ b →
      Disjoint (@cylinder ℤ (fun _ ↦ A) s {a}) (@cylinder ℤ (fun _ ↦ A) s {b}) :=
    fun a _ b _ hab ↦ Set.disjoint_left.2 fun η ha hb ↦
      hab (by simp only [cylinder, Set.mem_preimage, Set.mem_singleton_iff] at ha hb
              exact ha.symm.trans hb)
  rw [hU, measure_biUnion_finset hdisj (fun _ _ ↦ (MeasurableSet.of_discrete).cylinder),
    measure_biUnion_finset hdisj (fun _ _ ↦ (MeasurableSet.of_discrete).cylinder)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let b : ℤ → A := fun x ↦ if hx : x ∈ s then a ⟨x, hx⟩ else Classical.arbitrary A
  have hcyl : @cylinder ℤ (fun _ ↦ A) s {a} = (s : Set ℤ).pi (fun x ↦ {b x}) := by
    ext η; simp only [cylinder, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi,
      Finset.mem_coe, b]
    exact ⟨fun hη x hx ↦ by rw [dite_eq_left hx, ← hη]; rfl,
      fun hη ↦ funext fun ⟨x, hx⟩ ↦ by simpa [hx] using hη x hx⟩
  rw [hcyl, h s b]

/-- Diagonal slice configuration $(\mathrm{outcome}(\omega, (x, k - x)))_{x \in \mathbb{Z}}$
on $S_k$ for generalized percolation games. -/
noncomputable def genDiagSlice (k : ℤ) (ω : GenBoard) : ℤ → EnvelopeState :=
  fun x ↦ genOutcome ω (x, k - x)

@[simp] lemma genDiagSlice_apply (k : ℤ) (ω : GenBoard) (x : ℤ) :
    genDiagSlice k ω x = genOutcome ω (x, k - x) := rfl
lemma measurable_genDiagSlice (k : ℤ) : Measurable (genDiagSlice k) :=
  measurable_pi_iff.2 fun x ↦ measurable_genOutcome (x, k - x)

/-- Joint law $\mu_k$ of the generalized game outcomes along diagonal slice $S_k$. -/
noncomputable def genDiagLaw (p q r : ℝ) (hpqr : GenProbBounds p q r) (k : ℤ) :
    ProbabilityMeasure (ℤ → EnvelopeState) :=
  (genBoardMeasure p q r hpqr).map (genDiagSlice k)

lemma genDiagLaw_def (p q r : ℝ) (hpqr : GenProbBounds p q r) (k : ℤ) :
    genDiagLaw p q r hpqr k = (genBoardMeasure p q r hpqr).map (genDiagSlice k) := rfl

/-- Diagonal slice configuration $(\mathrm{outcome}(\omega, (x, k - x)))_{x \in \mathbb{Z}}$
on $S_k$ for bond percolation games. -/
noncomputable def bondDiagSlice (k : ℤ) (ω : BondBoard) : ℤ → EnvelopeState :=
  fun x ↦ bondOutcome ω (x, k - x)

@[simp] lemma bondDiagSlice_apply (k : ℤ) (ω : BondBoard) (x : ℤ) :
    bondDiagSlice k ω x = bondOutcome ω (x, k - x) := rfl
lemma measurable_bondDiagSlice (k : ℤ) : Measurable (bondDiagSlice k) :=
  measurable_pi_iff.2 fun x ↦ measurable_bondOutcome (x, k - x)

/-- Joint law $\mu'_k$ of the bond game outcomes along diagonal slice $S_k$. -/
noncomputable def bondDiagLaw (r' s' : ℝ) (hrs : BondProbBounds r' s') (k : ℤ) :
    ProbabilityMeasure (ℤ → EnvelopeState) :=
  (bondBoardMeasure r' s' hrs).map (bondDiagSlice k)

lemma bondDiagLaw_def (r' s' : ℝ) (hrs : BondProbBounds r' s') (k : ℤ) :
    bondDiagLaw r' s' hrs k = (bondBoardMeasure r' s' hrs).map (bondDiagSlice k) := rfl

private def shiftBoardMap {L : Type*} (dx dy : ℤ) (ω : (ℤ × ℤ) → L) : (ℤ × ℤ) → L :=
  fun v ↦ ω (v.1 + dx, v.2 + dy)

private def shiftEquiv (dx dy : ℤ) : (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun v := (v.1 + dx, v.2 + dy); invFun v := (v.1 - dx, v.2 - dy)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

private lemma measurable_shiftBoardMap {L : Type*} [MeasurableSpace L] (dx dy : ℤ) :
    Measurable (shiftBoardMap (L := L) dx dy) :=
  measurable_pi_iff.2 fun v ↦ measurable_pi_apply (v.1 + dx, v.2 + dy)

private lemma infinitePi_map_shiftBoard {L : Type*} [MeasurableSpace L] (μ : Measure L)
    [IsProbabilityMeasure μ] (dx dy : ℤ) :
    (Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ)).map (shiftBoardMap dx dy) =
      Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ) := by
  rw [show shiftBoardMap dx dy =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ ↦ L) (shiftEquiv dx dy).symm) by
    ext ω v; simp [shiftBoardMap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      shiftEquiv]]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ × ℤ ↦ μ) (shiftEquiv dx dy).symm

private lemma gWinLose_reindex (φ : ℤ × ℤ → ℤ × ℤ) (ψ : MoveDir → MoveDir) (hψ : Bijective ψ)
    (hmv : ∀ v d, φ (MoveDir.moveFrom v d) = MoveDir.moveFrom (φ v) (ψ d))
    (I : ℤ × ℤ → Option EnvelopeState) (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (n : ℕ) :
    (∀ v, latticeWinBy (I ∘ φ) (fun u d ↦ E (φ u) (ψ d)) v n ↔ latticeWinBy I E (φ v) n) ∧
      (∀ v, latticeLoseBy (I ∘ φ) (fun u d ↦ E (φ u) (ψ d)) v n ↔ latticeLoseBy I E (φ v) n) := by
  induction n with
  | zero => exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | succ n ih =>
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · change I (φ v) = some .W ∨ _ ↔ I (φ v) = some .W ∨ _
      refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun ⟨d, hd⟩ ↦ ⟨ψ d, ?_⟩, fun ⟨d, hd⟩ ↦ ?_⟩)
      · exact hd.elim Or.inl fun ⟨he, hl⟩ ↦ Or.inr ⟨he, by rw [← hmv]; exact (ih.2 _).1 hl⟩
      · obtain ⟨d', rfl⟩ := hψ.2 d
        exact ⟨d', hd.elim Or.inl fun ⟨he, hl⟩ ↦ Or.inr ⟨he, (ih.2 _).2 (by rwa [hmv])⟩⟩
    · change I (φ v) = some .L ∨ _ ↔ I (φ v) = some .L ∨ _
      refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h d ↦ ?_, fun h d ↦ ?_⟩)
      · obtain ⟨d', rfl⟩ := hψ.2 d
        exact (h d').elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, by rw [← hmv]; exact (ih.1 _).1 hw⟩
      · exact (h (ψ d)).elim Or.inl fun ⟨he, hw⟩ ↦ Or.inr ⟨he, (ih.1 _).2 (by rwa [hmv])⟩

private lemma gOutcome_reindex (φ : ℤ × ℤ → ℤ × ℤ) (ψ : MoveDir → MoveDir) (hψ : Bijective ψ)
    (hmv : ∀ v d, φ (MoveDir.moveFrom v d) = MoveDir.moveFrom (φ v) (ψ d))
    (I : ℤ × ℤ → Option EnvelopeState) (E : ℤ × ℤ → MoveDir → Option EnvelopeState) (v : ℤ × ℤ) :
    gOutcome (I ∘ φ) (fun u d ↦ E (φ u) (ψ d)) v = gOutcome I E (φ v) := by
  classical
  rw [gOutcome_def, gOutcome_def]
  simp only [exists_congr fun n ↦ (gWinLose_reindex φ ψ hψ hmv I E n).1 v,
    exists_congr fun n ↦ (gWinLose_reindex φ ψ hψ hmv I E n).2 v]

private lemma genOutcome_shiftBoard (dx dy : ℤ) (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome (shiftBoardMap dx dy ω) v = genOutcome ω (v.1 + dx, v.2 + dy) := by
  rw [genOutcome_eq_gOutcome, genOutcome_eq_gOutcome]
  have hE : genEdgeOut (shiftBoardMap dx dy ω) = fun u d ↦ genEdgeOut ω (u.1 + dx, u.2 + dy) d := by
    funext u d; simp only [genEdgeOut_def, genEdgeAt_def, shiftBoardMap]
    cases d <;> simp [show u.1 + 1 + dx = u.1 + dx + 1 by omega,
      show u.2 + 1 + dy = u.2 + dy + 1 by omega]
  rw [show genInitOutcome (shiftBoardMap dx dy ω) =
      genInitOutcome ω ∘ (fun u ↦ (u.1 + dx, u.2 + dy)) from rfl, hE]
  exact gOutcome_reindex _ id bijective_id
    (fun v d ↦ by cases d <;> simp <;> omega) (genInitOutcome ω) (genEdgeOut ω) v

private lemma bondOutcome_shiftBoard (dx dy : ℤ) (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome (shiftBoardMap dx dy ω) v = bondOutcome ω (v.1 + dx, v.2 + dy) := by
  rw [bondOutcome_eq_gOutcome, bondOutcome_eq_gOutcome]
  have hE : bondEdgeOut (shiftBoardMap dx dy ω) =
      fun u d ↦ bondEdgeOut ω (u.1 + dx, u.2 + dy) d := by
    funext u d; simp only [bondEdgeOut_def, bondEdgeAt_def, shiftBoardMap]
  rw [hE]
  exact gOutcome_reindex (fun u ↦ (u.1 + dx, u.2 + dy)) id bijective_id
    (fun v d ↦ by cases d <;> simp <;> omega)
    (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v

private def swDir : MoveDir → MoveDir | .right => .up | .up => .right

private lemma swDir_bijective : Bijective swDir :=
  ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all [swDir],
   fun d ↦ by cases d <;> [exact ⟨.up, rfl⟩; exact ⟨.right, rfl⟩]⟩

private lemma genOutcome_reflectBoard (ω : GenBoard) (v : ℤ × ℤ) :
    genOutcome (fun u ↦ ((ω (u.2, u.1)).1, (ω (u.2, u.1)).2.2, (ω (u.2, u.1)).2.1)) v =
      genOutcome ω (v.2, v.1) := by
  rw [genOutcome_eq_gOutcome, genOutcome_eq_gOutcome]
  have hE : genEdgeOut (fun u ↦ ((ω (u.2, u.1)).1, (ω (u.2, u.1)).2.2, (ω (u.2, u.1)).2.1)) =
      fun u d ↦ genEdgeOut ω (u.2, u.1) (swDir d) := by
    funext u d; simp only [genEdgeOut_def, genEdgeAt_def, swDir]; cases d <;> simp
  rw [show genInitOutcome (fun u ↦ ((ω (u.2, u.1)).1, (ω (u.2, u.1)).2.2, (ω (u.2, u.1)).2.1)) =
      genInitOutcome ω ∘ (fun u ↦ (u.2, u.1)) from rfl, hE]
  exact gOutcome_reindex _ swDir swDir_bijective (fun v d ↦ by cases d <;> simp [swDir])
    (genInitOutcome ω) (genEdgeOut ω) v

private lemma bondOutcome_reflectBoard (ω : BondBoard) (v : ℤ × ℤ) :
    bondOutcome (fun u ↦ ((ω (u.2, u.1)).2, (ω (u.2, u.1)).1)) v = bondOutcome ω (v.2, v.1) := by
  rw [bondOutcome_eq_gOutcome, bondOutcome_eq_gOutcome]
  have hE : bondEdgeOut (fun u ↦ ((ω (u.2, u.1)).2, (ω (u.2, u.1)).1)) =
      fun u d ↦ bondEdgeOut ω (u.2, u.1) (swDir d) := by
    funext u d; simp only [bondEdgeOut_def, bondEdgeAt_def, swDir]; cases d <;> rfl
  rw [hE]
  exact gOutcome_reindex (fun u ↦ (u.2, u.1)) swDir swDir_bijective
    (fun v d ↦ by cases d <;> simp [swDir])
    (fun _ ↦ (none : Option EnvelopeState)) (bondEdgeOut ω) v

private lemma diagLaw_eq_zero_general {L : Type*} [MeasurableSpace L] (μ : Measure L)
    [IsProbabilityMeasure μ] (outcome : ((ℤ × ℤ) → L) → ℤ × ℤ → EnvelopeState)
    (hmeas : ∀ v, Measurable (fun ω ↦ outcome ω v))
    (hshift : ∀ dx dy ω v, outcome (shiftBoardMap dx dy ω) v = outcome ω (v.1 + dx, v.2 + dy))
    (k : ℤ) :
    (Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ)).map (fun ω x ↦ outcome ω (x, k - x)) =
      (Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ)).map (fun ω x ↦ outcome ω (x, 0 - x)) := by
  have hm0 : Measurable (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) :=
    measurable_pi_iff.2 fun x ↦ hmeas _
  have hcomp : (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, k - x)) =
      (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) ∘ shiftBoardMap 0 k := by
    ext ω x; simp only [Function.comp_apply, hshift]; congr 1; ext <;> omega
  rw [hcomp, ← Measure.map_map hm0 (measurable_shiftBoardMap 0 k), infinitePi_map_shiftBoard]

/-- Shift invariance across diagonals: $\mu_k = \mu_0$ for all $k \in \mathbb{Z}$. -/
theorem genDiagLaw_eq_zero (p q r : ℝ) (hpqr : GenProbBounds p q r) (k : ℤ) :
    genDiagLaw p q r hpqr k = genDiagLaw p q r hpqr 0 := by
  refine Subtype.ext ?_
  change (genDiagLaw p q r hpqr k).toMeasure = (genDiagLaw p q r hpqr 0).toMeasure
  rw [genDiagLaw_def, genDiagLaw_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  exact diagLaw_eq_zero_general (genLocalPMF p q r hpqr).toMeasure genOutcome measurable_genOutcome
    genOutcome_shiftBoard k

/-- Shift invariance across diagonals: $\mu'_k = \mu'_0$ for all $k \in \mathbb{Z}$. -/
theorem bondDiagLaw_eq_zero (r' s' : ℝ) (hrs : BondProbBounds r' s') (k : ℤ) :
    bondDiagLaw r' s' hrs k = bondDiagLaw r' s' hrs 0 := by
  refine Subtype.ext ?_
  change (bondDiagLaw r' s' hrs k).toMeasure = (bondDiagLaw r' s' hrs 0).toMeasure
  rw [bondDiagLaw_def, bondDiagLaw_def, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map]
  exact diagLaw_eq_zero_general (bondLocalPMF r' s' hrs).toMeasure bondOutcome
    measurable_bondOutcome bondOutcome_shiftBoard k

private lemma diagLaw_isTransReflInvariant_general {L : Type*} [MeasurableSpace L]
    (μ : Measure L) [IsProbabilityMeasure μ] (swapL : L → L)
    (hmSwap : Measurable swapL) (hμSwap : μ.map swapL = μ)
    (outcome : ((ℤ × ℤ) → L) → ℤ × ℤ → EnvelopeState)
    (hmeas : ∀ v, Measurable (fun ω ↦ outcome ω v))
    (hshift : ∀ dx dy ω v, outcome (shiftBoardMap dx dy ω) v = outcome ω (v.1 + dx, v.2 + dy))
    (hrefl : ∀ ω v, outcome (fun u ↦ swapL (ω (u.2, u.1))) v = outcome ω (v.2, v.1)) :
    let μB : ProbabilityMeasure ((ℤ × ℤ) → L) :=
      ⟨Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ), inferInstance⟩
    IsTransReflInvariant (μB.map (fun ω x ↦ outcome ω (x, 0 - x))) := by
  intro μB
  have hm0 : Measurable (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) :=
    measurable_pi_iff.2 fun x ↦ hmeas _
  refine ⟨fun y ↦ Subtype.ext ?_, Subtype.ext ?_⟩
  · change ((μB.map _).map (shift1D y)).toMeasure = (μB.map _).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    have hcomp : shift1D y ∘ (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) =
        (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) ∘ shiftBoardMap y (-y) := by
      ext ω x; rw [Function.comp_apply, shift1D_apply, Function.comp_apply, hshift]
      congr 1; ext <;> omega
    rw [Measure.map_map (measurable_shift1D y) hm0, hcomp,
      ← Measure.map_map hm0 (measurable_shiftBoardMap y (-y))]
    exact congrArg (Measure.map _) (infinitePi_map_shiftBoard μ y (-y))
  · change ((μB.map _).map reflect1D).toMeasure = (μB.map _).toMeasure
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    let reflB : ((ℤ × ℤ) → L) → (ℤ × ℤ) → L := fun ω u ↦ swapL (ω (u.2, u.1))
    have hmReflB : Measurable reflB :=
      measurable_pi_iff.2 fun v ↦ hmSwap.comp (measurable_pi_apply (v.2, v.1))
    have hpi : (Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ)).map reflB =
        Measure.infinitePi (fun _ : ℤ × ℤ ↦ μ) := by
      let f₁ : ((ℤ × ℤ) → L) → (ℤ × ℤ) → L := fun ω u ↦ swapL (ω u)
      have hm1 : Measurable f₁ := measurable_pi_iff.2 fun v ↦ hmSwap.comp (measurable_pi_apply v)
      let e := MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ ↦ L) (Equiv.prodComm ℤ ℤ)
      rw [show reflB = f₁ ∘ e from rfl, ← Measure.map_map hm1 e.measurable,
        Measure.infinitePi_map_piCongrLeft (fun _ : ℤ × ℤ ↦ μ) (Equiv.prodComm ℤ ℤ),
        Measure.infinitePi_map_pi (μ := fun _ : ℤ × ℤ ↦ μ) (fun _ ↦ hmSwap)]
      simp_rw [hμSwap]
    have hcomp : reflect1D ∘ (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) =
        (fun (ω : (ℤ × ℤ) → L) x ↦ outcome ω (x, 0 - x)) ∘ reflB := by
      ext ω x; rw [Function.comp_apply, reflect1D_apply, Function.comp_apply, hrefl]
      congr 1; ext <;> omega
    rw [Measure.map_map measurable_reflect1D hm0, hcomp, ← Measure.map_map hm0 hmReflB]
    exact congrArg (Measure.map _) hpi

/-- Translation and reflection invariance of $\mu_0$ on $\{L, D, W\}^{\mathbb{Z}}$ (§7). -/
theorem genDiagLaw_isTransReflInvariant (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    IsTransReflInvariant (genDiagLaw p q r hpqr 0) := by
  let swapL : GenLocalLabel → GenLocalLabel := fun l ↦ (l.1, l.2.2, l.2.1)
  have hswap : ((genLocalPMF p q r hpqr).toMeasure).map swapL =
      (genLocalPMF p q r hpqr).toMeasure := by
    refine measure_eq_of_singleton_finite fun ⟨s, e₁, e₂⟩ ↦ ?_
    have hs : swapL ⁻¹' {(s, e₁, e₂)} = {(s, e₂, e₁)} := by
      ext ⟨a, b, c⟩; simp [swapL, Prod.ext_iff, and_comm]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hs,
      (genLocalPMF p q r hpqr).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (genLocalPMF p q r hpqr).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    simp [genLocalPMF_apply, mul_assoc, mul_comm (genEdgeProb r e₁)]
  exact diagLaw_isTransReflInvariant_general (genLocalPMF p q r hpqr).toMeasure swapL
    Measurable.of_discrete hswap genOutcome measurable_genOutcome genOutcome_shiftBoard
    genOutcome_reflectBoard

/-- Translation and reflection invariance of $\mu'_0$ on $\{L, D, W\}^{\mathbb{Z}}$ (§7). -/
theorem bondDiagLaw_isTransReflInvariant (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    IsTransReflInvariant (bondDiagLaw r' s' hrs 0) := by
  let swapL : BondLocalLabel → BondLocalLabel := fun l ↦ (l.2, l.1)
  have hswap : ((bondLocalPMF r' s' hrs).toMeasure).map swapL =
      (bondLocalPMF r' s' hrs).toMeasure := by
    refine measure_eq_of_singleton_finite fun ⟨e₁, e₂⟩ ↦ ?_
    have hs : swapL ⁻¹' {(e₁, e₂)} = {(e₂, e₁)} := by
      ext ⟨a, b⟩; simp [swapL, Prod.ext_iff, and_comm]
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hs,
      (bondLocalPMF r' s' hrs).toMeasure_apply_singleton _ (measurableSet_singleton _),
      (bondLocalPMF r' s' hrs).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    simp [bondLocalPMF_apply, mul_comm]
  exact diagLaw_isTransReflInvariant_general (bondLocalPMF r' s' hrs).toMeasure swapL
    Measurable.of_discrete hswap bondOutcome measurable_bondOutcome bondOutcome_shiftBoard
    bondOutcome_reflectBoard

/-- General diagonal-slice step equality for any PCA alphabet `A` and local update rule. -/
lemma step_diagonal_law_general {L A : Type*} [Nonempty L] [Finite L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Nonempty A] [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A]
    (lPMF : PMF L) (slice0 slice1 : ((ℤ × ℤ) → L) → ℤ → A) (rule : L → A → A → A)
    (F : OneDimPCA A) (k : ℤ)
    (hm0 : ∀ x, Measurable (fun ω ↦ slice0 ω x)) (hm1 : ∀ x, Measurable (fun ω ↦ slice1 ω x))
    (hrec : ∀ ω x, slice0 ω x = rule (ω (x, k - x)) (slice1 ω (x + 1)) (slice1 ω x))
    (hdep : ∀ (x : ℤ) (ω₁ ω₂ : (ℤ × ℤ) → L),
      (∀ u : ℤ × ℤ, k + 1 ≤ u.1 + u.2 → ω₁ u = ω₂ u) → slice1 ω₁ x = slice1 ω₂ x)
    (hpmf : ∀ a₀ a₁ b : A, lPMF.toMeasure {l | rule l a₀ a₁ = b} = ENNReal.ofReal (F.φ a₁ a₀ b))
    (hcomm : ∀ a₀ a₁ b, F.φ a₀ a₁ b = F.φ a₁ a₀ b) :
    let μB : ProbabilityMeasure ((ℤ × ℤ) → L) :=
      ⟨Measure.infinitePi (fun _ : ℤ × ℤ ↦ lPMF.toMeasure), inferInstance⟩
    F.step (μB.map slice1) = μB.map slice0 := by
  classical
  intro μB
  apply Subtype.ext
  change (F.step (μB.map slice1)).toMeasure = (μB.map slice0).toMeasure
  refine eq_of_pi_singleton fun s b ↦ ?_
  let μ₀ : Measure ((ℤ × ℤ) → L) := Measure.infinitePi (fun _ : ℤ × ℤ ↦ lPMF.toMeasure)
  have hm1' : Measurable slice1 := measurable_pi_iff.2 hm1
  have hm0' : Measurable slice0 := measurable_pi_iff.2 hm0
  let C : Set (ℤ → A) := (s : Set ℤ).pi (fun x ↦ {b x})
  have hC : MeasurableSet C :=
    MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_singleton _
  rw [F.step_apply _ hC, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  change (∫⁻ η, F.nextMeasure η C ∂(μ₀.map slice1)) = (μ₀.map slice0) C
  rw [Measure.map_apply hm0' hC, lintegral_map (f := fun η ↦ F.nextMeasure η C)
    ((Measure.measurable_coe hC).comp F.measurable_nextMeasure) hm1']
  have hlhs_integrand : ∀ ω : (ℤ × ℤ) → L, F.nextMeasure (slice1 ω) C =
      ∏ x ∈ s, ENNReal.ofReal (F.φ (slice1 ω (x + 1)) (slice1 ω x) (b x)) := fun ω ↦ by
    rw [F.nextMeasure_pi_singleton (slice1 ω) s b,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ F.φ_nonneg _ _ _)]
    exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun x _ ↦ hcomm _ _ _)
  simp_rw [hlhs_integrand]
  let S : Finset (ℤ × ℤ) := s.image (fun x ↦ (x, k - x))
  let e := splitFinsetEquiv (X := fun _ : ℤ × ℤ ↦ L) S
  let defL : L := Classical.arbitrary L
  have hm_compl : ∀ (x : ℤ) (p₁ : S → L) (p₂ : {u // u ∉ S} → L),
      slice1 (e.symm (p₁, p₂)) x = slice1 (fun u ↦ if hu : u ∈ S then defL else p₂ ⟨u, hu⟩) x :=
    fun x p₁ p₂ ↦ hdep x _ _ fun u hu ↦ by
      have huS : u ∉ S := fun hu_mem ↦ by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hu_mem
        obtain ⟨hy1, hy2⟩ := Prod.ext_iff.1 hy; dsimp at hy1 hy2; omega
      simp [e, splitFinsetEquiv, huS]
  have hm_prod : Measurable (fun p : (S → L) × ({u // u ∉ S} → L) ↦
      ∏ x ∈ s, ENNReal.ofReal (F.φ (slice1 (e.symm p) (x + 1)) (slice1 (e.symm p) x) (b x))) :=
    Finset.measurable_prod s fun x _ ↦
      (Measurable.of_discrete (f := fun q : A × A ↦ ENNReal.ofReal (F.φ q.1 q.2 (b x)))).comp
        (((hm1 _).comp e.symm.measurable).prodMk ((hm1 _).comp e.symm.measurable))
  have hlhs_eq : (∫⁻ ω, ∏ x ∈ s, ENNReal.ofReal (F.φ (slice1 ω (x + 1)) (slice1 ω x) (b x)) ∂μ₀) =
      ∫⁻ p, ∏ x ∈ s, ENNReal.ofReal
        (F.φ (slice1 (e.symm p) (x + 1)) (slice1 (e.symm p) x) (b x)) ∂(μ₀.map e) := by
    rw [lintegral_map hm_prod e.measurable]; simp_rw [e.symm_apply_apply]
  have hrhs_eq : μ₀ (slice0 ⁻¹' C) = ∫⁻ p,
      (e.symm ⁻¹' (slice0 ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ₀.map e) := by
    rw [show (fun _ : (S → L) × ({u // u ∉ S} → L) ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      lintegral_indicator_one ((hm0' hC).preimage e.symm.measurable),
      Measure.map_apply e.measurable ((hm0' hC).preimage e.symm.measurable)]
    congr 1; ext ω; simp
  rw [hrhs_eq, hlhs_eq, infinitePi_map_splitFinset,
    lintegral_prod_symm _
      (measurable_const.indicator ((hm0' hC).preimage e.symm.measurable)).aemeasurable,
    lintegral_prod_symm _ hm_prod.aemeasurable]
  congr 1; ext p₂
  let ω₂ : (ℤ × ℤ) → L := fun u ↦ if hu : u ∈ S then defL else p₂ ⟨u, hu⟩
  let a₀ : ℤ → A := fun x ↦ slice1 ω₂ (x + 1)
  let a₁ : ℤ → A := fun x ↦ slice1 ω₂ x
  have hl_cst : (fun p₁ : S → L ↦ ∏ x ∈ s, ENNReal.ofReal
        (F.φ (slice1 (e.symm (p₁, p₂)) (x + 1)) (slice1 (e.symm (p₁, p₂)) x) (b x))) =
      fun _ ↦ ∏ x ∈ s, ENNReal.ofReal (F.φ (a₀ x) (a₁ x) (b x)) := by
    ext p₁; refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [hm_compl (x + 1) p₁ p₂, hm_compl x p₁ p₂]
  have hr_set : ∀ p₁ : S → L, (e.symm (p₁, p₂) ∈ slice0 ⁻¹' C) ↔
      p₁ ∈ Set.univ.pi (fun v : S ↦ {l | rule l (a₀ v.1.1) (a₁ v.1.1) = b v.1.1}) := fun p₁ ↦ by
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, C, Set.mem_singleton_iff,
      Set.mem_univ, forall_const, Set.mem_ofPred_eq]
    refine ⟨fun h ⟨v, hv⟩ ↦ ?_, fun h x hx ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      have hrecx := hrec (e.symm (p₁, p₂)) x
      rw [show e.symm (p₁, p₂) (x, k - x) = p₁ ⟨(x, k - x), hv⟩ by simp [e, splitFinsetEquiv, hv],
        hm_compl (x + 1) p₁ p₂, hm_compl x p₁ p₂] at hrecx
      have hmemx := h x hx
      dsimp [a₀, a₁]
      rw [← hrecx]; exact hmemx
    · have hv : (x, k - x) ∈ S := Finset.mem_image.2 ⟨x, hx, rfl⟩
      have hrecx := hrec (e.symm (p₁, p₂)) x
      rw [show e.symm (p₁, p₂) (x, k - x) = p₁ ⟨(x, k - x), hv⟩ by simp [e, splitFinsetEquiv, hv],
        hm_compl (x + 1) p₁ p₂, hm_compl x p₁ p₂] at hrecx
      rw [hrecx]; exact h ⟨(x, k - x), hv⟩
  have hpi_ind : (fun p₁ : S → L ↦
        (e.symm ⁻¹' (slice0 ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p₁, p₂)) =
      (Set.univ.pi (fun v : S ↦ {l | rule l (a₀ v.1.1) (a₁ v.1.1) = b v.1.1})).indicator
        (fun _ ↦ 1) := by
    ext p₁; by_cases hp : e.symm (p₁, p₂) ∈ slice0 ⁻¹' C
    · have hp' := (hr_set p₁).1 hp; simp [Set.indicator, hp, hp']
    · have hp' : p₁ ∉ Set.univ.pi (fun v : S ↦ {l | rule l (a₀ v.1.1) (a₁ v.1.1) = b v.1.1}) :=
        fun h ↦ hp ((hr_set p₁).2 h)
      simp [Set.indicator, hp, hp']
  rw [hl_cst, lintegral_const, measure_univ, mul_one, hpi_ind,
    show (fun _ : S → L ↦ (1 : ℝ≥0∞)) = 1 from rfl,
    lintegral_indicator_one (MeasurableSet.univ_pi fun _ ↦ (Set.toFinite _).measurableSet),
    Measure.pi_pi, Finset.univ_eq_attach,
    Finset.prod_attach S (fun v : ℤ × ℤ ↦ lPMF.toMeasure {l | rule l (a₀ v.1) (a₁ v.1) = b v.1})]
  simp_rw [hpmf]
  rw [Finset.prod_image
    (f := fun v : ℤ × ℤ ↦ ENNReal.ofReal (F.φ (a₁ v.1) (a₀ v.1) (b v.1)))
    (g := fun x ↦ (x, k - x)) (fun _ _ _ _ hxy ↦ (Prod.ext_iff.1 hxy).1)]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [hcomm]

lemma genLocalPMF_localGenRule (p q r : ℝ) (hpqr : GenProbBounds p q r)
    (a₀ a₁ b : EnvelopeState) :
    (genLocalPMF p q r hpqr).toMeasure {l | localGenRule l a₀ a₁ = b} =
      ENNReal.ofReal (genEnvTrans p q r a₁ a₀ b) := by
  have hs : {l : GenLocalLabel | localGenRule l a₀ a₁ = b} =
      ⋃ l ∈ Finset.univ.filter (fun l : GenLocalLabel ↦ localGenRule l a₀ a₁ = b),
        ({l} : Set GenLocalLabel) := by ext l; simp
  rw [hs, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [(genLocalPMF p q r hpqr).toMeasure_apply_singleton _ (measurableSet_singleton _),
    genLocalPMF_apply]
  have hnn : ∀ l : GenLocalLabel,
      0 ≤ siteProb p q l.1 * genEdgeProb r l.2.1 * genEdgeProb r l.2.2 := fun l ↦
    mul_nonneg (mul_nonneg (siteProb_nonneg hpqr.p_nonneg hpqr.q_nonneg hpqr.add_le_one l.1)
      (genEdgeProb_nonneg hpqr.r_nonneg hpqr.r_le_one l.2.1))
      (genEdgeProb_nonneg hpqr.r_nonneg hpqr.r_le_one l.2.2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hnn l), Finset.sum_filter]
  congr 1; rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, SiteLabel.sum_univ, GenEdgeLabel.sum_univ]
  cases a₀ <;> cases a₁ <;> cases b <;>
    simp [localGenRule_def, siteProb_def, genEdgeProb_def] <;> ring

lemma bondLocalPMF_localBondRule (r' s' : ℝ) (hrs : BondProbBounds r' s')
    (a₀ a₁ b : EnvelopeState) :
    (bondLocalPMF r' s' hrs).toMeasure {l | localBondRule l a₀ a₁ = b} =
      ENNReal.ofReal (bondEnvTrans r' s' a₁ a₀ b) := by
  have hs : {l : BondLocalLabel | localBondRule l a₀ a₁ = b} =
      ⋃ l ∈ Finset.univ.filter (fun l : BondLocalLabel ↦ localBondRule l a₀ a₁ = b),
        ({l} : Set BondLocalLabel) := by ext l; simp
  rw [hs, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.2 hxy)
    (fun _ _ ↦ measurableSet_singleton _)]
  simp_rw [(bondLocalPMF r' s' hrs).toMeasure_apply_singleton _ (measurableSet_singleton _),
    bondLocalPMF_apply]
  have hnn : ∀ l : BondLocalLabel, 0 ≤ siteProb r' s' l.1 * siteProb r' s' l.2 := fun l ↦
    mul_nonneg (siteProb_nonneg hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one l.1)
      (siteProb_nonneg hrs.r'_nonneg hrs.s'_nonneg hrs.add_le_one l.2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ hnn l), Finset.sum_filter]
  congr 1; rw [Fintype.sum_prod_type]; simp_rw [SiteLabel.sum_univ]
  cases a₀ <;> cases a₁ <;> cases b <;> simp [localBondRule_def, siteProb_def] <;> ring

/-- One-step pushforward identity $\widehat{G}_{p,q,r} \mu_{k+1} = \mu_k$ (§7). -/
theorem genDiagLaw_step_eq (p q r : ℝ) (hpqr : GenProbBounds p q r) (k : ℤ) :
    (genEnvPCA p q r hpqr).step (genDiagLaw p q r hpqr (k + 1)) = genDiagLaw p q r hpqr k :=
  step_diagonal_law_general (genLocalPMF p q r hpqr) (genDiagSlice k) (genDiagSlice (k + 1))
    localGenRule (genEnvPCA p q r hpqr) k
    (fun x ↦ measurable_genOutcome _) (fun x ↦ measurable_genOutcome _)
    (fun ω x ↦ by
      have h := genOutcome_eq_localGenRule ω (x, k - x)
      simpa [genDiagSlice_apply, show (x + 1, k - x) = (x + 1, k + 1 - (x + 1)) by ext <;> omega,
        show (x, k - x + 1) = (x, k + 1 - x) by ext <;> omega] using h)
    (fun x ω₁ ω₂ h ↦ by
      rw [genDiagSlice_apply, genOutcome_eq_gOutcome, genDiagSlice_apply, genOutcome_eq_gOutcome]
      refine gOutcome_dependsOn_upper (x, k + 1 - x) (fun u a b ↦ ?_) (fun u d a b ↦ ?_)
      · rw [genInitOutcome_def, genInitOutcome_def, h u (by omega)]
      · have hu := h u (by omega); have hr := h (u.1 + 1, u.2) (by omega)
        have hu' := h (u.1, u.2 + 1) (by omega)
        cases d <;> simp only [genEdgeOut_def, genEdgeAt_right, genEdgeAt_up,
          MoveDir.moveFrom_right, MoveDir.moveFrom_up, hu, hr, hu'])
    (genLocalPMF_localGenRule p q r hpqr) (genEnvTrans_comm p q r)

/-- Stationarity of the diagonal slice law $\mu_0$ under $\widehat{G}_{p,q,r}$ (§7). -/
theorem genDiagLaw_isStationary (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genEnvPCA p q r hpqr).IsStationary (genDiagLaw p q r hpqr 0) := by
  rw [OneDimPCA.isStationary_iff]
  nth_rw 1 [← genDiagLaw_eq_zero p q r hpqr (0 + 1)]
  exact genDiagLaw_step_eq p q r hpqr 0

/-- One-step pushforward identity $\widehat{E}_{r',s'} \mu'_{k+1} = \mu'_k$ (§7). -/
theorem bondDiagLaw_step_eq (r' s' : ℝ) (hrs : BondProbBounds r' s') (k : ℤ) :
    (bondEnvPCA r' s' hrs).step (bondDiagLaw r' s' hrs (k + 1)) = bondDiagLaw r' s' hrs k :=
  step_diagonal_law_general (bondLocalPMF r' s' hrs) (bondDiagSlice k) (bondDiagSlice (k + 1))
    localBondRule (bondEnvPCA r' s' hrs) k
    (fun x ↦ measurable_bondOutcome _) (fun x ↦ measurable_bondOutcome _)
    (fun ω x ↦ by
      have h := bondOutcome_eq_localBondRule ω (x, k - x)
      simpa [bondDiagSlice_apply, show (x + 1, k - x) = (x + 1, k + 1 - (x + 1)) by ext <;> omega,
        show (x, k - x + 1) = (x, k + 1 - x) by ext <;> omega] using h)
    (fun x ω₁ ω₂ h ↦ by
      simp_rw [bondDiagSlice_apply, bondOutcome_eq_gOutcome]
      refine gOutcome_dependsOn_upper (x, k + 1 - x) (fun _ _ _ ↦ rfl) (fun u d a b ↦ ?_)
      have hu := h u (by omega)
      cases d <;> simp only [bondEdgeOut_def, bondEdgeAt_right, bondEdgeAt_up, hu])
    (bondLocalPMF_localBondRule r' s' hrs) (bondEnvTrans_comm r' s')

/-- Stationarity of the diagonal slice law $\mu'_0$ under $\widehat{E}_{r',s'}$ (§7). -/
theorem bondDiagLaw_isStationary (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondEnvPCA r' s' hrs).IsStationary (bondDiagLaw r' s' hrs 0) := by
  rw [OneDimPCA.isStationary_iff]
  nth_rw 1 [← bondDiagLaw_eq_zero r' s' hrs (0 + 1)]
  exact bondDiagLaw_step_eq r' s' hrs 0

private lemma drawProb_eq_cylProb_D_general {B : Type*} [MeasurableSpace B]
    (μB : ProbabilityMeasure B) (outcome : B → ℤ × ℤ → EnvelopeState)
    (isDraw : B → ℤ × ℤ → Prop) (slice0 : B → ℤ → EnvelopeState)
    (law0 : ProbabilityMeasure (ℤ → EnvelopeState))
    (hlaw : law0 = μB.map slice0) (hms : Measurable slice0)
    (hslice : ∀ ω, slice0 ω 0 = outcome ω (0, 0))
    (hD : ∀ ω v, outcome ω v = .D ↔ isDraw ω v) :
    (μB : Measure B).real {ω | isDraw ω (0, 0)} = cylProb law0 [.D] := by
  rw [cylProb_def, hlaw, ProbabilityMeasure.toMeasure_map, measureReal_def, measureReal_def,
    Measure.map_apply hms (measurableSet_wordCyl 0 [.D])]
  congr 2; ext ω; simp [wordCyl_singleton, hslice, hD]

private lemma allVerticesNoDraw_iff_general {B : Type*} [MeasurableSpace B]
    (μB : ProbabilityMeasure B) (outcome : B → ℤ × ℤ → EnvelopeState)
    (isDraw : B → ℤ × ℤ → Prop) (diagLaw : ℤ → ProbabilityMeasure (ℤ → EnvelopeState))
    (hslice : ∀ k, Measurable (fun ω x ↦ outcome ω (x, k - x)))
    (hlaw : ∀ k, (diagLaw k : Measure (ℤ → EnvelopeState)) =
      (μB : Measure B).map (fun ω x ↦ outcome ω (x, k - x)))
    (heq0 : ∀ k, diagLaw k = diagLaw 0) (hT : IsTransInvariant (diagLaw 0))
    (hD : ∀ ω v, outcome ω v = .D ↔ isDraw ω v) :
    (μB : Measure B).real {ω | ∃ v : ℤ × ℤ, isDraw ω v} = 0 ↔ cylProb (diagLaw 0) [.D] = 0 := by
  have hv_eq : ∀ v : ℤ × ℤ, (μB : Measure B).real {ω | isDraw ω v} = cylProb (diagLaw 0) [.D] :=
    fun ⟨x, y⟩ ↦ by
      have h1 : (diagLaw (x + y) : Measure (ℤ → EnvelopeState)).real (wordCyl x [.D]) =
          cylProb (diagLaw 0) [.D] := by
        rw [heq0 (x + y), measureReal_wordCyl_eq_cylProb hT x [.D]]
      rw [← h1, hlaw (x + y), measureReal_def, measureReal_def,
        Measure.map_apply (hslice (x + y)) (measurableSet_wordCyl x [.D])]
      congr 2; ext ω; simp [wordCyl_singleton, hD]
  have hunion : {ω : B | ∃ v : ℤ × ℤ, isDraw ω v} = ⋃ v : ℤ × ℤ, {ω : B | isDraw ω v} := by
    ext ω; simp
  rw [hunion, measureReal_def, ENNReal.toReal_eq_zero_iff]
  simp only [measure_ne_top, or_false, MeasureTheory.measure_iUnion_null_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have h0 := hv_eq (0, 0)
    rw [measureReal_def, h (0, 0), ENNReal.toReal_zero] at h0; exact h0.symm
  · have hv0 := (hv_eq v).trans h
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hv0
    exact hv0.resolve_right (measure_ne_top _ _)

/-- Equivalence between the draw probability from `(0, 0)` and $\mu_0(D)$ in the generalized
game. -/
theorem genDrawProb_eq_cylProb_D (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | GenIsDraw ω (0, 0)} =
      cylProb (genDiagLaw p q r hpqr 0) [.D] :=
  drawProb_eq_cylProb_D_general (genBoardMeasure p q r hpqr) genOutcome GenIsDraw (genDiagSlice 0)
    (genDiagLaw p q r hpqr 0) (genDiagLaw_def p q r hpqr 0) (measurable_genDiagSlice 0)
    (fun ω ↦ by simp [genDiagSlice_apply]) genOutcome_eq_D_iff

/-- Equivalence between almost surely having no draw at any vertex in $\mathbb{Z}^2$ and
$\mu_0(D) = 0$ in the generalized game. -/
theorem genAllVerticesNoDraw_iff_cylProb_D_eq_zero (p q r : ℝ) (hpqr : GenProbBounds p q r) :
    (genBoardMeasure p q r hpqr : Measure GenBoard).real {ω | ∃ v : ℤ × ℤ, GenIsDraw ω v} = 0 ↔
      cylProb (genDiagLaw p q r hpqr 0) [.D] = 0 :=
  allVerticesNoDraw_iff_general (genBoardMeasure p q r hpqr) genOutcome GenIsDraw
    (genDiagLaw p q r hpqr) measurable_genDiagSlice
    (fun k ↦ by rw [genDiagLaw_def, ProbabilityMeasure.toMeasure_map]; rfl)
    (genDiagLaw_eq_zero p q r hpqr) (genDiagLaw_isTransReflInvariant p q r hpqr).1
    genOutcome_eq_D_iff

/-- Equivalence between the draw probability from `(0, 0)` and $\mu'_0(D)$ in the bond game. -/
theorem bondDrawProb_eq_cylProb_D (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | BondIsDraw ω (0, 0)} =
      cylProb (bondDiagLaw r' s' hrs 0) [.D] :=
  drawProb_eq_cylProb_D_general (bondBoardMeasure r' s' hrs) bondOutcome BondIsDraw
    (bondDiagSlice 0) (bondDiagLaw r' s' hrs 0) (bondDiagLaw_def r' s' hrs 0)
    (measurable_bondDiagSlice 0) (fun ω ↦ by simp [bondDiagSlice_apply]) bondOutcome_eq_D_iff

/-- Equivalence between almost surely having no draw at any vertex in $\mathbb{Z}^2$ and
$\mu'_0(D) = 0$ in the bond game. -/
theorem bondAllVerticesNoDraw_iff_cylProb_D_eq_zero (r' s' : ℝ) (hrs : BondProbBounds r' s') :
    (bondBoardMeasure r' s' hrs : Measure BondBoard).real {ω | ∃ v : ℤ × ℤ, BondIsDraw ω v} = 0 ↔
      cylProb (bondDiagLaw r' s' hrs 0) [.D] = 0 :=
  allVerticesNoDraw_iff_general (bondBoardMeasure r' s' hrs) bondOutcome BondIsDraw
    (bondDiagLaw r' s' hrs) measurable_bondDiagSlice
    (fun k ↦ by rw [bondDiagLaw_def, ProbabilityMeasure.toMeasure_map]; rfl)
    (bondDiagLaw_eq_zero r' s' hrs) (bondDiagLaw_isTransReflInvariant r' s' hrs).1
    bondOutcome_eq_D_iff

end Papers.arxiv_2405_12199
