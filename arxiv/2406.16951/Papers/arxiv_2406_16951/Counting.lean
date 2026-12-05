module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import «Papers».arxiv_2406_16951.Defs

import Mathlib.Data.Finset.Sort

/-!
# Interior Counting Bijection and Equation (6)

Formalization of the rank-and-region encoding of interior tight fuzzy equivalence classes
$\mathcal{F}_{n,0}(k)$ and Equation (6) (`\label{equation:6}`, line 155) of Venkat Murali and
Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`):

- `tightCard₀_eq_f₀Formula`: $F_{n,0}(k) = \sum_{r=0}^n \binom{k+r}{r} r!\, S(n, r)$.
-/

public section

namespace Papers.arxiv_2406_16951

open unitInterval

section InteriorCounting

private lemma fin_succ_le_of_lt {m : ℕ} {i j : Fin (m + 1)} (hij : i < j) :
    i.succ ≤ j.castSucc :=
  Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij)

private lemma orderIso_fin_ext {r : ℕ} {α : Type*} [Preorder α] (e₁ e₂ : Fin r ≃o α) :
    e₁ = e₂ := by
  ext j
  let φ : Fin r ≃o Fin r := e₁.trans e₂.symm
  have hφ : φ j = j :=
    le_antisymm (by simpa [φ] using φ.symm.strictMono.id_le (φ j)) (φ.strictMono.id_le j)
  simpa [φ] using congr_arg e₂ hφ

private lemma orderEmbOfFin_map_univ {r m : ℕ} (f : Fin r ↪o Fin m) :
    (Finset.univ.map f.toEmbedding).orderEmbOfFin (by simp) = f := by
  have hcard : (Finset.univ.map f.toEmbedding).card = r := by simp
  let e₁ : Fin r ≃o Finset.univ.map f.toEmbedding :=
    (Finset.univ.map f.toEmbedding).orderIsoOfFin hcard
  let e₂ : Fin r ≃o Finset.univ.map f.toEmbedding :=
    RelIso.ofSurjective
      { toFun := fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        inj' := fun _ _ h ↦ f.injective (Subtype.mk.inj h)
        map_rel_iff' := f.map_rel_iff' }
      (fun ⟨u, hu⟩ ↦ by
        rw [Finset.mem_map] at hu; obtain ⟨i, -, hi⟩ := hu; exact ⟨i, Subtype.ext hi⟩)
  ext i
  exact congr_arg (fun φ ↦ (φ i).1.1) (orderIso_fin_ext e₁ e₂)

private noncomputable def spikeRegion {k : ℕ} (a : SpikeConfig k) {α : unitInterval}
    (h0 : (0 : unitInterval) < α) (_ : α < 1) (_ : a.SpikeAvoid α) : Fin (k + 1) := by
  classical
  let S : Finset (Fin (k + 1)) :=
    Finset.univ.filter (fun j : Fin (k + 1) ↦ a.point j.castSucc < α)
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [a.zero_eq] using h0⟩⟩
  exact S.max' hS

private lemma spikeRegion_mem {k : ℕ} (a : SpikeConfig k) {α : unitInterval}
    (h0 : (0 : unitInterval) < α) (h1 : α < 1) (hav : a.SpikeAvoid α) :
    a.point (spikeRegion a h0 h1 hav).castSucc < α ∧
      α < a.point (spikeRegion a h0 h1 hav).succ := by
  classical
  dsimp only [spikeRegion]
  set S : Finset (Fin (k + 1)) :=
    Finset.univ.filter (fun j : Fin (k + 1) ↦ a.point j.castSucc < α)
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa [a.zero_eq] using h0⟩⟩
  set i := S.max' hS
  have hlow : a.point i.castSucc < α := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨hlow, lt_of_le_of_ne ?_ ?_⟩
  · by_contra hlt; rw [not_le] at hlt
    by_cases hik : i.1 + 1 < k + 1
    · exact Nat.not_succ_le_self i.1
        (Finset.le_max' S ⟨i.1 + 1, hik⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · have hik_eq : i.1 = k := by omega
      have hlast : i.succ = Fin.last (k + 1) := by ext; simp [hik_eq]
      rw [hlast, a.last_eq] at hlt; exact not_lt_of_ge h1.le hlt
  · by_cases hik : i.1 < k
    · have hsucc_eq : i.succ = (⟨i.1, hik⟩ : Fin k).succ.castSucc := by ext; simp
      rw [hsucc_eq]; exact hav ⟨i.1, hik⟩
    · have hik_eq : i.1 = k := by omega
      have hlast : i.succ = Fin.last (k + 1) := by ext; simp [hik_eq]
      rw [hlast, a.last_eq]; exact h1.ne

private lemma spikeRegion_unique {k : ℕ} (a : SpikeConfig k) {α : unitInterval}
    (h0 : (0 : unitInterval) < α) (h1 : α < 1) (hav : a.SpikeAvoid α) {i : Fin (k + 1)}
    (hlow : a.point i.castSucc < α) (hhigh : α < a.point i.succ) :
    spikeRegion a h0 h1 hav = i := by
  obtain ⟨hlow', hhigh'⟩ := spikeRegion_mem a h0 h1 hav
  set j := spikeRegion a h0 h1 hav
  by_contra hne
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact not_lt_of_ge ((a.strictMono.monotone (fin_succ_le_of_lt hji)).trans hlow.le) hhigh'
  · exact not_lt_of_ge ((a.strictMono.monotone (fin_succ_le_of_lt hij)).trans hlow'.le) hhigh

private lemma spikeRegion_monotone {k : ℕ} (a : SpikeConfig k) {α β : unitInterval}
    (hα0 : (0 : unitInterval) < α) (hα1 : α < 1) (hαv : a.SpikeAvoid α)
    (hβ0 : (0 : unitInterval) < β) (hβ1 : β < 1) (hβv : a.SpikeAvoid β)
    (hαβ : α ≤ β) :
    spikeRegion a hα0 hα1 hαv ≤ spikeRegion a hβ0 hβ1 hβv := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨hlowα, _⟩ := spikeRegion_mem a hα0 hα1 hαv
  obtain ⟨_, hhighβ⟩ := spikeRegion_mem a hβ0 hβ1 hβv
  exact not_lt_of_ge hαβ
    (lt_of_lt_of_le hhighβ ((a.strictMono.monotone (fin_succ_le_of_lt hlt)).trans hlowα.le))

private lemma spikeRegion_congr {k : ℕ} (a : SpikeConfig k) {α β : unitInterval} (hαβ : α = β)
    (hα0 : (0 : unitInterval) < α) (hα1 : α < 1) (hαv : a.SpikeAvoid α)
    (hβ0 : (0 : unitInterval) < β) (hβ1 : β < 1) (hβv : a.SpikeAvoid β) :
    spikeRegion a hα0 hα1 hαv = spikeRegion a hβ0 hβ1 hβv := by
  subst hαβ; rfl

private noncomputable def synthVal {k r : ℕ} (a : SpikeConfig k) (reg : Fin r → Fin (k + 1))
    (j : Fin r) : unitInterval :=
  let i := reg j
  let lo : ℝ := (a.point i.castSucc : ℝ)
  let hi : ℝ := (a.point i.succ : ℝ)
  let t : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hlo0 : 0 ≤ lo := (a.point i.castSucc).2.1
  have hhi1 : hi ≤ 1 := (a.point i.succ).2.2
  have hlohi : lo < hi := a.strictMono (Fin.castSucc_lt_succ (i := i))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]; rw [div_lt_one (by positivity)]
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ j.2)
  ⟨lo + t * (hi - lo), by constructor <;> nlinarith⟩

private lemma synthVal_bounds {k r : ℕ} (a : SpikeConfig k) (reg : Fin r → Fin (k + 1))
    (j : Fin r) :
    a.point (reg j).castSucc < synthVal a reg j ∧
      synthVal a reg j < a.point (reg j).succ := by
  dsimp only [synthVal]
  set i := reg j
  set lo : ℝ := (a.point i.castSucc : ℝ)
  set hi : ℝ := (a.point i.succ : ℝ)
  set t : ℝ := ((j.1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
  have hlohi : lo < hi := a.strictMono (Fin.castSucc_lt_succ (i := i))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]; rw [div_lt_one (by positivity)]
    exact Nat.cast_lt.mpr (Nat.succ_lt_succ j.2)
  change lo < lo + t * (hi - lo) ∧ lo + t * (hi - lo) < hi
  constructor <;> nlinarith

private lemma synthVal_interior {k r : ℕ} (a : SpikeConfig k) (reg : Fin r → Fin (k + 1))
    (j : Fin r) :
    (0 : unitInterval) < synthVal a reg j ∧ synthVal a reg j < 1 := by
  obtain ⟨hlow, hhigh⟩ := synthVal_bounds a reg j
  exact ⟨lt_of_le_of_lt unitInterval.nonneg' hlow, lt_of_lt_of_le hhigh unitInterval.le_one'⟩

private lemma synthVal_spikeAvoid {k r : ℕ} (a : SpikeConfig k) (reg : Fin r → Fin (k + 1))
    (j : Fin r) : a.SpikeAvoid (synthVal a reg j) := by
  obtain ⟨hlow, hhigh⟩ := synthVal_bounds a reg j
  intro m hm
  rcases le_or_gt m.succ.castSucc (reg j).castSucc with hle | hgt
  · exact not_lt_of_ge (hm ▸ a.strictMono.monotone hle) hlow
  · exact not_lt_of_ge (hm ▸ a.strictMono.monotone (fin_succ_le_of_lt hgt)) hhigh

private lemma synthVal_strictMono {k r : ℕ} (a : SpikeConfig k) {reg : Fin r → Fin (k + 1)}
    (hreg : Monotone reg) : StrictMono (synthVal a reg) := by
  intro j₁ j₂ hj
  obtain ⟨hlow₁, hhigh₁⟩ := synthVal_bounds a reg j₁
  obtain ⟨hlow₂, hhigh₂⟩ := synthVal_bounds a reg j₂
  rcases lt_or_eq_of_le (hreg hj.le) with hlt | heq
  · exact lt_trans hhigh₁ (lt_of_le_of_lt (a.strictMono.monotone (fin_succ_le_of_lt hlt)) hlow₂)
  · change (synthVal a reg j₁ : ℝ) < (synthVal a reg j₂ : ℝ)
    dsimp only [synthVal]
    rw [heq]
    set i := reg j₂
    set lo : ℝ := (a.point i.castSucc : ℝ)
    set hi : ℝ := (a.point i.succ : ℝ)
    set t₁ : ℝ := ((j₁.1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
    set t₂ : ℝ := ((j₂.1 + 1 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)
    have hlohi : lo < hi := a.strictMono (Fin.castSucc_lt_succ (i := i))
    have ht12 : t₁ < t₂ := by
      dsimp [t₁, t₂]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hj)) (by positivity)
    nlinarith

private abbrev Code₀ (k n : ℕ) : Type :=
  Σ r : Fin (n + 1),
    {rk : Fin n → Fin r.1 // Function.Surjective rk} ×
      {reg : Fin r.1 → Fin (k + 1) // Monotone reg}

private noncomputable def code₀ToClass {k n : ℕ} (a : SpikeConfig k) (c : Code₀ k n) :
    TightFuzzyClass₀ a (Fin n) :=
  Quotient.mk (extendedSetoid₀ a (Fin n))
    ⟨⟨⟨fun x ↦ synthVal a c.2.2.1 (c.2.1.1 x)⟩, fun x ↦ synthVal_spikeAvoid a c.2.2.1 (c.2.1.1 x)⟩,
      fun x ↦ synthVal_interior a c.2.2.1 (c.2.1.1 x)⟩

private noncomputable def classToCode₀ {k n : ℕ} (a : SpikeConfig k) :
    TightFuzzyClass₀ a (Fin n) → Code₀ k n := by
  classical
  exact Quotient.lift
    (fun μ : TightFuzzySet₀ a (Fin n) ↦
      let S : Finset unitInterval := Finset.univ.image (fun x : Fin n ↦ μ.1.toLFuzzySet x)
      have hr : S.card < n + 1 := Nat.lt_succ_of_le ((Finset.card_image_le).trans (by simp))
      let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let rk : Fin n → Fin S.card := fun x ↦
        e.symm ⟨μ.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      have hrk : Function.Surjective rk := fun j ↦ by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (e j).2
        refine ⟨x, ?_⟩
        have hsub :
            (⟨μ.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩ : S) = e j :=
          Subtype.ext hx
        dsimp only [rk]; rw [hsub, OrderIso.symm_apply_apply]
      let reg : Fin S.card → Fin (k + 1) := fun j ↦
        have hj_mem : ∃ x : Fin n, μ.1.toLFuzzySet x = (e j).1 := by
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (e j).2; exact ⟨x, hx⟩
        let x := Classical.choose hj_mem
        have hx : μ.1.toLFuzzySet x = (e j).1 := Classical.choose_spec hj_mem
        spikeRegion a (hx ▸ (μ.2 x).1) (hx ▸ (μ.2 x).2) (hx ▸ μ.1.avoid_spikes x)
      have hreg : Monotone reg := fun j₁ j₂ hj ↦
        spikeRegion_monotone _ _ _ _ _ _ _ (Subtype.coe_le_coe.mpr (e.monotone hj))
      ⟨⟨S.card, hr⟩, ⟨rk, hrk⟩, ⟨reg, hreg⟩⟩)
    (fun μ ν (h : extendedEquiv a μ.1.toLFuzzySet ν.1.toLFuzzySet) ↦ by
      have hreg_eq : ∀ x : Fin n,
          spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x) =
            spikeRegion a (ν.2 x).1 (ν.2 x).2 (ν.1.avoid_spikes x) := by
        intro x
        set i := spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)
        obtain ⟨hlow, hhigh⟩ := spikeRegion_mem a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)
        have hν_box := (h.2.1 i x x).mp ⟨hhigh, le_rfl, hlow⟩
        exact (spikeRegion_unique a (ν.2 x).1 (ν.2 x).2 (ν.1.avoid_spikes x)
          hν_box.2.2 hν_box.1).symm
      have hle_iff : ∀ x y : Fin n, μ.1.toLFuzzySet x ≤ μ.1.toLFuzzySet y ↔
          ν.1.toLFuzzySet x ≤ ν.1.toLFuzzySet y := by
        intro x y
        set ix := spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)
        set iy := spikeRegion a (μ.2 y).1 (μ.2 y).2 (μ.1.avoid_spikes y)
        obtain ⟨hlowx, hhighx⟩ := spikeRegion_mem a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)
        obtain ⟨hlowy, hhighy⟩ := spikeRegion_mem a (μ.2 y).1 (μ.2 y).2 (μ.1.avoid_spikes y)
        have hlowx' : a.point ix.castSucc < ν.1.toLFuzzySet x := by
          have := (spikeRegion_mem a (ν.2 x).1 (ν.2 x).2 (ν.1.avoid_spikes x)).1
          rwa [← hreg_eq x] at this
        have hhighx' : ν.1.toLFuzzySet x < a.point ix.succ := by
          have := (spikeRegion_mem a (ν.2 x).1 (ν.2 x).2 (ν.1.avoid_spikes x)).2
          rwa [← hreg_eq x] at this
        have hlowy' : a.point iy.castSucc < ν.1.toLFuzzySet y := by
          have := (spikeRegion_mem a (ν.2 y).1 (ν.2 y).2 (ν.1.avoid_spikes y)).1
          rwa [← hreg_eq y] at this
        have hhighy' : ν.1.toLFuzzySet y < a.point iy.succ := by
          have := (spikeRegion_mem a (ν.2 y).1 (ν.2 y).2 (ν.1.avoid_spikes y)).2
          rwa [← hreg_eq y] at this
        rcases lt_trichotomy ix iy with hlt | heq | hgt
        · have hstep := fin_succ_le_of_lt hlt
          exact iff_of_true
            ((hhighx.trans_le (a.strictMono.monotone hstep)).trans hlowy).le
            ((hhighx'.trans_le (a.strictMono.monotone hstep)).trans hlowy').le
        · have hhighy_ix : μ.1.toLFuzzySet y < a.point ix.succ := heq ▸ hhighy
          rw [← heq] at hhighy'
          exact ⟨fun hxy ↦ ((h.2.1 ix y x).mp ⟨hhighy_ix, hxy, hlowx⟩).2.1,
            fun hxy ↦ ((h.2.1 ix y x).mpr ⟨hhighy', hxy, hlowx'⟩).2.1⟩
        · have hstep := fin_succ_le_of_lt hgt
          exact iff_of_false
            (not_le_of_gt ((hhighy.trans_le (a.strictMono.monotone hstep)).trans hlowx))
            (not_le_of_gt ((hhighy'.trans_le (a.strictMono.monotone hstep)).trans hlowx'))
      set Sμ := Finset.univ.image (fun x : Fin n ↦ μ.1.toLFuzzySet x)
      set Sν := Finset.univ.image (fun x : Fin n ↦ ν.1.toLFuzzySet x)
      let f : Sμ ↪o Sν :=
        { toFun := fun u ↦
            let x := Classical.choose (Finset.mem_image.mp u.2)
            ⟨ν.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
          inj' := fun u₁ u₂ h ↦ by
            let x₁ := Classical.choose (Finset.mem_image.mp u₁.2)
            let x₂ := Classical.choose (Finset.mem_image.mp u₂.2)
            have hx₁ : μ.1.toLFuzzySet x₁ = u₁.1 :=
              (Classical.choose_spec (Finset.mem_image.mp u₁.2)).2
            have hx₂ : μ.1.toLFuzzySet x₂ = u₂.1 :=
              (Classical.choose_spec (Finset.mem_image.mp u₂.2)).2
            have hνx : ν.1.toLFuzzySet x₁ = ν.1.toLFuzzySet x₂ := Subtype.mk.inj h
            apply Subtype.ext; rw [← hx₁, ← hx₂]
            exact le_antisymm ((hle_iff x₁ x₂).mpr hνx.le) ((hle_iff x₂ x₁).mpr hνx.symm.le)
          map_rel_iff' := by
            intro u₁ u₂
            let x₁ := Classical.choose (Finset.mem_image.mp u₁.2)
            let x₂ := Classical.choose (Finset.mem_image.mp u₂.2)
            have hx₁ : μ.1.toLFuzzySet x₁ = u₁.1 :=
              (Classical.choose_spec (Finset.mem_image.mp u₁.2)).2
            have hx₂ : μ.1.toLFuzzySet x₂ = u₂.1 :=
              (Classical.choose_spec (Finset.mem_image.mp u₂.2)).2
            change ν.1.toLFuzzySet x₁ ≤ ν.1.toLFuzzySet x₂ ↔ u₁.1 ≤ u₂.1
            rw [← hx₁, ← hx₂, ← hle_iff x₁ x₂] }
      have hcard : Sμ.card = Sν.card := by
        rw [← Fintype.card_coe Sμ, ← Fintype.card_coe Sν]
        apply le_antisymm (Fintype.card_le_of_embedding f.toEmbedding)
        let g : Sν ↪o Sμ :=
          { toFun := fun u ↦
              let x := Classical.choose (Finset.mem_image.mp u.2)
              ⟨μ.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
            inj' := fun u₁ u₂ h ↦ by
              let x₁ := Classical.choose (Finset.mem_image.mp u₁.2)
              let x₂ := Classical.choose (Finset.mem_image.mp u₂.2)
              have hx₁ : ν.1.toLFuzzySet x₁ = u₁.1 :=
                (Classical.choose_spec (Finset.mem_image.mp u₁.2)).2
              have hx₂ : ν.1.toLFuzzySet x₂ = u₂.1 :=
                (Classical.choose_spec (Finset.mem_image.mp u₂.2)).2
              have hμx : μ.1.toLFuzzySet x₁ = μ.1.toLFuzzySet x₂ := Subtype.mk.inj h
              apply Subtype.ext; rw [← hx₁, ← hx₂]
              exact le_antisymm ((hle_iff x₁ x₂).mp hμx.le) ((hle_iff x₂ x₁).mp hμx.symm.le)
            map_rel_iff' := by
              intro u₁ u₂
              let x₁ := Classical.choose (Finset.mem_image.mp u₁.2)
              let x₂ := Classical.choose (Finset.mem_image.mp u₂.2)
              have hx₁ : ν.1.toLFuzzySet x₁ = u₁.1 :=
                (Classical.choose_spec (Finset.mem_image.mp u₁.2)).2
              have hx₂ : ν.1.toLFuzzySet x₂ = u₂.1 :=
                (Classical.choose_spec (Finset.mem_image.mp u₂.2)).2
              change μ.1.toLFuzzySet x₁ ≤ μ.1.toLFuzzySet x₂ ↔ u₁.1 ≤ u₂.1
              rw [← hx₁, ← hx₂, hle_iff x₁ x₂] }
        exact Fintype.card_le_of_embedding g.toEmbedding
      let eIso : Sμ ≃o Sν :=
        RelIso.ofSurjective f
          ((Fintype.bijective_iff_injective_and_card f).mpr
            ⟨f.injective, by simpa [Fintype.card_coe] using hcard⟩).2
      have he_iso : (Sμ.orderIsoOfFin rfl).trans eIso = Sν.orderIsoOfFin hcard.symm :=
        orderIso_fin_ext _ _
      have hcode_eq : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < n + 1) (hr₂ : r₂ < n + 1) (h12 : r₁ = r₂)
          (rk₁ : {rk : Fin n → Fin r₁ // Function.Surjective rk})
          (rk₂ : {rk : Fin n → Fin r₂ // Function.Surjective rk})
          (reg₁ : {reg : Fin r₁ → Fin (k + 1) // Monotone reg})
          (reg₂ : {reg : Fin r₂ → Fin (k + 1) // Monotone reg}),
          (∀ x : Fin n, (rk₁.1 x).1 = (rk₂.1 x).1) →
          (∀ j : Fin r₁, reg₁.1 j = reg₂.1 ⟨j.1, h12 ▸ j.2⟩) →
          (⟨⟨r₁, hr₁⟩, (rk₁, reg₁)⟩ : Code₀ k n) = ⟨⟨r₂, hr₂⟩, (rk₂, reg₂)⟩ := by
        intro r₁ r₂ hr₁ hr₂ h12 rk₁ rk₂ reg₁ reg₂ hrk hreg
        subst h12
        have hrk' : rk₁ = rk₂ := Subtype.ext (funext fun x ↦ Fin.ext (hrk x))
        have hreg' : reg₁ = reg₂ := Subtype.ext (funext fun j ↦ hreg j)
        subst hrk'; subst hreg'; rfl
      refine hcode_eq _ _ hcard _ _ _ _ (fun x ↦ ?_) (fun j ↦ ?_)
      · set j₁ := (Sμ.orderIsoOfFin rfl).symm
          ⟨μ.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        set j₂ := (Sν.orderIsoOfFin rfl).symm
          ⟨ν.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
        have h1 : (Sμ.orderIsoOfFin rfl j₁).1 = μ.1.toLFuzzySet x :=
          congrArg Subtype.val ((Sμ.orderIsoOfFin rfl).apply_symm_apply _)
        have he1 : (eIso (Sμ.orderIsoOfFin rfl j₁)).1 = ν.1.toLFuzzySet x := by
          dsimp only [eIso, f]; set u := Sμ.orderIsoOfFin rfl j₁
          let x₀ := Classical.choose (Finset.mem_image.mp u.2)
          have hx₀ : μ.1.toLFuzzySet x₀ = u.1 :=
            (Classical.choose_spec (Finset.mem_image.mp u.2)).2
          have hμ_eq : μ.1.toLFuzzySet x₀ = μ.1.toLFuzzySet x := hx₀.trans h1
          exact le_antisymm ((hle_iff x₀ x).mp hμ_eq.le) ((hle_iff x x₀).mp hμ_eq.symm.le)
        have hstep := congr_arg (fun φ ↦ (φ j₁).1) he_iso
        have hj_eq : j₂ = ⟨j₁.1, hcard ▸ j₁.2⟩ := by
          apply (Sν.orderIsoOfFin rfl).injective; apply Subtype.ext
          have h2 : (Sν.orderIsoOfFin rfl j₂).1 = ν.1.toLFuzzySet x :=
            congrArg Subtype.val ((Sν.orderIsoOfFin rfl).apply_symm_apply _)
          rw [h2, ← he1]; exact hstep
        exact congr_arg Fin.val hj_eq.symm
      · have hj_iso : (Sν.orderIsoOfFin rfl ⟨j.1, hcard ▸ j.2⟩).1 =
            (eIso (Sμ.orderIsoOfFin rfl j)).1 :=
          (congr_arg (fun φ ↦ (φ j).1) he_iso).symm
        let u := Sμ.orderIsoOfFin rfl j
        have hexμ : ∃ x : Fin n, μ.1.toLFuzzySet x = u.1 := by
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp u.2; exact ⟨x, hx⟩
        let xμ := Classical.choose hexμ
        have hxμ : μ.1.toLFuzzySet xμ = u.1 := Classical.choose_spec hexμ
        let v := Sν.orderIsoOfFin rfl ⟨j.1, hcard ▸ j.2⟩
        have hexν : ∃ x : Fin n, ν.1.toLFuzzySet x = v.1 := by
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp v.2; exact ⟨x, hx⟩
        let xν := Classical.choose hexν
        have hxν : ν.1.toLFuzzySet xν = v.1 := Classical.choose_spec hexν
        have hx₀_eq : ν.1.toLFuzzySet xμ = ν.1.toLFuzzySet xν := by
          rw [hxν, hj_iso]
          let x' := Classical.choose (Finset.mem_image.mp u.2)
          have hx' : μ.1.toLFuzzySet x' = u.1 :=
            (Classical.choose_spec (Finset.mem_image.mp u.2)).2
          have hμ_eq : μ.1.toLFuzzySet x' = μ.1.toLFuzzySet xμ := hx'.trans hxμ.symm
          change ν.1.toLFuzzySet xμ = ν.1.toLFuzzySet x'
          exact le_antisymm ((hle_iff xμ x').mp hμ_eq.symm.le) ((hle_iff x' xμ).mp hμ_eq.le)
        have h1 := spikeRegion_congr a hxμ.symm
          (hxμ ▸ (μ.2 xμ).1) (hxμ ▸ (μ.2 xμ).2) (hxμ ▸ μ.1.avoid_spikes xμ)
          (μ.2 xμ).1 (μ.2 xμ).2 (μ.1.avoid_spikes xμ)
        have h2 := spikeRegion_congr a hxν.symm
          (hxν ▸ (ν.2 xν).1) (hxν ▸ (ν.2 xν).2) (hxν ▸ ν.1.avoid_spikes xν)
          (ν.2 xν).1 (ν.2 xν).2 (ν.1.avoid_spikes xν)
        have h3 : spikeRegion a (ν.2 xμ).1 (ν.2 xμ).2 (ν.1.avoid_spikes xμ) =
            spikeRegion a (ν.2 xν).1 (ν.2 xν).2 (ν.1.avoid_spikes xν) := by
          obtain ⟨hl, hh⟩ := spikeRegion_mem a (ν.2 xν).1 (ν.2 xν).2 (ν.1.avoid_spikes xν)
          exact spikeRegion_unique _ _ _ _ (hx₀_eq.symm ▸ hl) (hx₀_eq.symm ▸ hh)
        exact h1.trans ((hreg_eq xμ).trans (h3.trans h2.symm)))

/-- Equivalence between `TightFuzzyClass₀ a (Fin n)` and discrete rank-region codes `Code₀ k n`. -/
private noncomputable def tightFuzzyClass₀EquivCode₀ {k n : ℕ} (a : SpikeConfig k) :
    TightFuzzyClass₀ a (Fin n) ≃ Code₀ k n where
  toFun := classToCode₀ a
  invFun := code₀ToClass a
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h μ =>
      apply Quotient.sound
      change extendedEquiv a _ μ.1.toLFuzzySet
      classical
      set S : Finset unitInterval := Finset.univ.image (fun x : Fin n ↦ μ.1.toLFuzzySet x)
      let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let rk : Fin n → Fin S.card := fun x ↦
        e.symm ⟨μ.1.toLFuzzySet x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      let reg : Fin S.card → Fin (k + 1) := fun j ↦
        have hj_mem : ∃ x : Fin n, μ.1.toLFuzzySet x = (e j).1 := by
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (e j).2; exact ⟨x, hx⟩
        let x := Classical.choose hj_mem
        have hx : μ.1.toLFuzzySet x = (e j).1 := Classical.choose_spec hj_mem
        spikeRegion a (hx ▸ (μ.2 x).1) (hx ▸ (μ.2 x).2) (hx ▸ μ.1.avoid_spikes x)
      have hreg : Monotone reg := fun j₁ j₂ hj ↦
        spikeRegion_monotone _ _ _ _ _ _ _ (Subtype.coe_le_coe.mpr (e.monotone hj))
      have hreg_rk : ∀ x : Fin n,
          reg (rk x) = spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x) := by
        intro x; dsimp only [reg]; set j := rk x
        have hj_val : (e j).1 = μ.1.toLFuzzySet x :=
          congrArg Subtype.val (e.apply_symm_apply _)
        have hex : ∃ y : Fin n, μ.1.toLFuzzySet y = (e j).1 := by
          obtain ⟨y, -, hy⟩ := Finset.mem_image.mp (e j).2; exact ⟨y, hy⟩
        let x₀ := Classical.choose hex
        have hx₀ : μ.1.toLFuzzySet x₀ = (e j).1 := Classical.choose_spec hex
        obtain ⟨hl, hh⟩ := spikeRegion_mem a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)
        have hl' :
            a.point (spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)).castSucc <
              (e j).1 := by
          rwa [hj_val]
        have hh' :
            (e j).1 < a.point (spikeRegion a (μ.2 x).1 (μ.2 x).2 (μ.1.avoid_spikes x)).succ := by
          rwa [hj_val]
        exact spikeRegion_unique a (hx₀ ▸ (μ.2 x₀).1) (hx₀ ▸ (μ.2 x₀).2)
          (hx₀ ▸ μ.1.avoid_spikes x₀) hl' hh'
      have hle_rk : ∀ x y : Fin n, rk x ≤ rk y ↔ μ.1.toLFuzzySet x ≤ μ.1.toLFuzzySet y := by
        intro x y; rw [← OrderIso.le_iff_le e]; simp [rk]
      refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩
      · rw [a.last_eq]
        exact iff_of_false (synthVal_interior a reg (rk x)).2.ne (μ.2 x).2.ne
      · change (a.point i.succ > synthVal a reg (rk x) ∧
            synthVal a reg (rk x) ≥ synthVal a reg (rk y) ∧
            synthVal a reg (rk y) > a.point i.castSucc) ↔
          (a.point i.succ > μ.1.toLFuzzySet x ∧
            μ.1.toLFuzzySet x ≥ μ.1.toLFuzzySet y ∧
            μ.1.toLFuzzySet y > a.point i.castSucc)
        have hbox_s : ∀ z : Fin n,
            (a.point i.succ > synthVal a reg (rk z) ∧ synthVal a reg (rk z) > a.point i.castSucc) ↔
              reg (rk z) = i := by
          intro z
          obtain ⟨hl, hh⟩ := synthVal_bounds a reg (rk z)
          obtain ⟨hl', hh'⟩ := synthVal_interior a reg (rk z)
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨h ▸ hh, h ▸ hl⟩⟩
          exact (spikeRegion_unique a hl' hh' (synthVal_spikeAvoid a reg (rk z)) hl hh).symm.trans
            (spikeRegion_unique a hl' hh' (synthVal_spikeAvoid a reg (rk z)) h2 h1)
        have hbox_μ : ∀ z : Fin n,
            (a.point i.succ > μ.1.toLFuzzySet z ∧ μ.1.toLFuzzySet z > a.point i.castSucc) ↔
              spikeRegion a (μ.2 z).1 (μ.2 z).2 (μ.1.avoid_spikes z) = i := by
          intro z
          obtain ⟨hl, hh⟩ := spikeRegion_mem a (μ.2 z).1 (μ.2 z).2 (μ.1.avoid_spikes z)
          exact ⟨fun ⟨h1, h2⟩ ↦ spikeRegion_unique a (μ.2 z).1 (μ.2 z).2 (μ.1.avoid_spikes z) h2 h1,
            fun h ↦ ⟨h ▸ hh, h ▸ hl⟩⟩
        have hord : synthVal a reg (rk x) ≥ synthVal a reg (rk y) ↔
            μ.1.toLFuzzySet x ≥ μ.1.toLFuzzySet y := by
          change synthVal a reg (rk y) ≤ synthVal a reg (rk x) ↔
            μ.1.toLFuzzySet y ≤ μ.1.toLFuzzySet x
          rw [(synthVal_strictMono a hreg).le_iff_le, hle_rk y x]
        have hsplit : ∀ (lo hi u v : unitInterval),
            (hi > u ∧ u ≥ v ∧ v > lo) ↔ ((hi > u ∧ u > lo) ∧ (hi > v ∧ v > lo) ∧ u ≥ v) :=
          fun _ _ _ _ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, lt_of_lt_of_le h3 h2⟩,
            ⟨lt_of_le_of_lt h2 h1, h3⟩, h2⟩, fun ⟨⟨h1, _⟩, ⟨_, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
        rw [hsplit, hsplit, hbox_s x, hbox_s y, hord, hreg_rk x, hreg_rk y, ← hbox_μ x, ← hbox_μ y]
      · rw [a.zero_eq]
        exact iff_of_false (synthVal_interior a reg (rk x)).1.ne' (μ.2 x).1.ne'
  right_inv := by
    rintro ⟨⟨r, hr⟩, ⟨rk, hrk⟩, ⟨reg, hreg⟩⟩
    dsimp only [classToCode₀, code₀ToClass, Quotient.lift_mk]
    classical
    let val : Fin r ↪o unitInterval := OrderEmbedding.ofStrictMono _ (synthVal_strictMono a hreg)
    set S : Finset unitInterval := Finset.univ.image (fun x : Fin n ↦ val (rk x))
    have hS_eq : S = Finset.univ.map val.toEmbedding := by
      ext u
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨rk x, hx⟩, fun ⟨j, hj⟩ ↦ let ⟨x, hx⟩ := hrk j; ⟨x, hx ▸ hj⟩⟩
    have hcard : S.card = r := by rw [hS_eq, Finset.card_map, Finset.card_fin]
    let eVal : Fin r ≃o S :=
      RelIso.ofSurjective
        { toFun := fun j ↦
            ⟨val j, by rw [hS_eq]; exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
          inj' := fun j₁ j₂ h ↦ val.injective (Subtype.mk.inj h)
          map_rel_iff' := val.map_rel_iff' }
        (fun ⟨u, hu⟩ ↦ by
          rw [hS_eq, Finset.mem_map] at hu; obtain ⟨j, -, hj⟩ := hu; exact ⟨j, Subtype.ext hj⟩)
    have he_iso : S.orderIsoOfFin rfl = (Fin.castOrderIso hcard).trans eVal :=
      orderIso_fin_ext _ _
    have he_val : ∀ j : Fin S.card, (S.orderIsoOfFin rfl j).1 = val ⟨j.1, hcard ▸ j.2⟩ := by
      intro j
      exact congr_arg (fun φ ↦ (φ j).1) he_iso
    have hcode_eq : ∀ {r₁ r₂ : ℕ} (hr₁ : r₁ < n + 1) (hr₂ : r₂ < n + 1) (h12 : r₁ = r₂)
        (rk₁ : {rk : Fin n → Fin r₁ // Function.Surjective rk})
        (rk₂ : {rk : Fin n → Fin r₂ // Function.Surjective rk})
        (reg₁ : {reg : Fin r₁ → Fin (k + 1) // Monotone reg})
        (reg₂ : {reg : Fin r₂ → Fin (k + 1) // Monotone reg}),
        (∀ x : Fin n, (rk₁.1 x).1 = (rk₂.1 x).1) →
        (∀ j : Fin r₁, reg₁.1 j = reg₂.1 ⟨j.1, h12 ▸ j.2⟩) →
        (⟨⟨r₁, hr₁⟩, (rk₁, reg₁)⟩ : Code₀ k n) = ⟨⟨r₂, hr₂⟩, (rk₂, reg₂)⟩ := by
      intro r₁ r₂ hr₁ hr₂ h12 rk₁ rk₂ reg₁ reg₂ hrk' hreg'
      subst h12
      have h1 : rk₁ = rk₂ := Subtype.ext (funext fun x ↦ Fin.ext (hrk' x))
      have h2 : reg₁ = reg₂ := Subtype.ext (funext fun j ↦ hreg' j)
      subst h1; subst h2; rfl
    refine hcode_eq _ _ hcard _ _ _ _ (fun x ↦ ?_) (fun j ↦ ?_)
    · set j := (S.orderIsoOfFin rfl).symm
        ⟨val (rk x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      have hj_eq : (S.orderIsoOfFin rfl j).1 = val (rk x) :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
      rw [he_val j] at hj_eq
      exact congr_arg Fin.val (val.injective hj_eq)
    · let u := S.orderIsoOfFin rfl j
      have hex : ∃ x : Fin n, val (rk x) = u.1 := by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp u.2; exact ⟨x, hx⟩
      let x₀ := Classical.choose hex
      have hx₀ : val (rk x₀) = u.1 := Classical.choose_spec hex
      have hval_eq : synthVal a reg (rk x₀) = synthVal a reg (Fin.cast hcard j) :=
        hx₀.trans (he_val j)
      have hrk_x₀ : rk x₀ = Fin.cast hcard j :=
        (synthVal_strictMono a hreg).injective (a₁ := rk x₀) (a₂ := Fin.cast hcard j) hval_eq
      have hsp := spikeRegion_congr a hx₀.symm
        (hx₀ ▸ (synthVal_interior a reg (rk x₀)).1)
        (hx₀ ▸ (synthVal_interior a reg (rk x₀)).2)
        (hx₀ ▸ synthVal_spikeAvoid a reg (rk x₀))
        (synthVal_interior a reg (rk x₀)).1
        (synthVal_interior a reg (rk x₀)).2
        (synthVal_spikeAvoid a reg (rk x₀))
      obtain ⟨hl₀, hh₀⟩ := synthVal_bounds a reg (rk x₀)
      have hreg_x₀ : spikeRegion a
          (synthVal_interior a reg (rk x₀)).1
          (synthVal_interior a reg (rk x₀)).2
          (synthVal_spikeAvoid a reg (rk x₀)) = reg (rk x₀) :=
        spikeRegion_unique _ _ _ _ hl₀ hh₀
      have hcast : Fin.cast hcard j = ⟨j.1, hcard ▸ j.2⟩ := Fin.ext rfl
      dsimp only
      exact hsp.trans (hreg_x₀.trans (congr_arg reg (hrk_x₀.trans hcast)))

/-- Cardinality of monotone maps `Fin r → Fin (k + 1)` equals `(k + r).choose r`. -/
private lemma card_monotone_fin (k r : ℕ) :
    Fintype.card {reg : Fin r → Fin (k + 1) // Monotone reg} = (k + r).choose r := by
  let e : {reg : Fin r → Fin (k + 1) // Monotone reg} ≃
      (Finset.powersetCard r (Finset.univ : Finset (Fin (k + r)))) :=
    { toFun := fun ⟨reg, hreg⟩ ↦
        let f : Fin r ↪o Fin (k + r) :=
          OrderEmbedding.ofStrictMono
            (fun j : Fin r ↦ ⟨(reg j).1 + j.1, by omega⟩)
            (fun j₁ j₂ hj ↦ Fin.lt_def.mpr (by have := hreg hj.le; dsimp; omega))
        ⟨Finset.univ.map f.toEmbedding,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let f : Fin r ↪o Fin (k + r) := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
        have hf_step : ∀ (j : Fin r) (d : ℕ) (hd : j.1 + d < r),
            (f j).1 + d ≤ (f ⟨j.1 + d, hd⟩).1 := by
          intro j d; induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have hlt : (f ⟨j.1 + d, by omega⟩).1 < (f ⟨j.1 + d + 1, hd⟩).1 :=
              f.strictMono (Fin.lt_def.mpr (by dsimp; omega))
            have h1 := ih (by omega)
            have heq : (⟨j.1 + (d + 1), hd⟩ : Fin r) = ⟨j.1 + d + 1, hd⟩ := by ext; simp; omega
            rw [heq]; omega
        have hf_upper : ∀ j : Fin r, (f j).1 - j.1 < k + 1 := by
          intro j
          have h := hf_step j (r - 1 - j.1) (by omega)
          have hbound : (f ⟨j.1 + (r - 1 - j.1), by omega⟩).1 < k + r := (f _).2
          omega
        ⟨fun j ↦ ⟨(f j).1 - j.1, hf_upper j⟩, fun j₁ j₂ hj ↦ by
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact le_rfl
          · have h := hf_step j₁ (j₂.1 - j₁.1) (by omega)
            have heq : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin r) = j₂ := by ext; simp; omega
            rw [heq] at h
            exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)⟩
      left_inv := fun ⟨reg, hreg⟩ ↦ by
        ext j
        dsimp only; rw [orderEmbOfFin_map_univ]
        change ((reg j).1 + j.1) - j.1 = (reg j).1
        omega
      right_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        set f : Fin r ↪o Fin (k + r) := s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2
        have hf_id : ∀ j : Fin r, j.1 ≤ (f j).1 := by
          intro ⟨m, hm⟩
          induction m with
          | zero => exact Nat.zero_le _
          | succ m ihm =>
            have hlt : (f ⟨m, Nat.lt_of_succ_lt hm⟩).1 < (f ⟨m + 1, hm⟩).1 :=
              f.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self m))
            have him : m ≤ (f ⟨m, Nat.lt_of_succ_lt hm⟩).1 := ihm (Nat.lt_of_succ_lt hm)
            change m + 1 ≤ (f ⟨m + 1, hm⟩).1
            omega
        have hemb :
            (OrderEmbedding.ofStrictMono
              (fun j : Fin r ↦ (⟨((f j).1 - j.1) + j.1, by omega⟩ : Fin (k + r)))
              (fun j₁ j₂ hj ↦ by
                have := f.strictMono hj
                exact Fin.lt_def.mpr (by dsimp; omega))).toEmbedding = f.toEmbedding := by
          ext j; have := hf_id j
          change ((f j).1 - j.1) + j.1 = (f j).1
          omega
        dsimp only; rw [hemb]
        have hrange : Set.range f = (s : Set (Fin (k + r))) := by
          dsimp only [f]
          rw [Finset.range_orderEmbOfFin]
        ext x
        rw [Finset.mem_map, ← Finset.mem_coe, ← hrange]
        simp only [Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding, Set.mem_range] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Cardinality of surjections `Fin n → Fin r` equals `r! * S(n, r)`. -/
private lemma card_surjective_fin (n r : ℕ) :
    Fintype.card {rk : Fin n → Fin r // Function.Surjective rk} =
      r.factorial * n.stirlingSecond r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      have : Unique {rk : Fin 0 → Fin 0 // Function.Surjective rk} :=
        { default := ⟨fun i ↦ i.elim0, fun j ↦ j.elim0⟩
          uniq := fun a ↦ Subtype.ext (funext fun i ↦ i.elim0) }
      simp [Fintype.card_unique]
    | succ m =>
      have hemp : IsEmpty {rk : Fin 0 → Fin (m + 1) // Function.Surjective rk} :=
        ⟨fun rk ↦ by obtain ⟨i, _⟩ := rk.2 0; exact i.elim0⟩
      simp
  | succ n ih =>
    cases r with
    | zero =>
      have hemp : IsEmpty {rk : Fin (n + 1) → Fin 0 // Function.Surjective rk} :=
        ⟨fun rk ↦ (rk.1 0).elim0⟩
      simp
    | succ m =>
      let P (rk : {rk : Fin (n + 1) → Fin (m + 1) // Function.Surjective rk}) : Prop :=
        Function.Surjective (fun i : Fin n ↦ rk.1 i.castSucc)
      have hsplit : Fintype.card {rk : Fin (n + 1) → Fin (m + 1) // Function.Surjective rk} =
          Fintype.card {rk // P rk} + Fintype.card {rk // ¬ P rk} := by
        rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl P).symm
      let rem (y₀ : Fin (m + 1)) (z : Fin (m + 1)) (hne : z ≠ y₀) : Fin m :=
        have hv : z.1 ≠ y₀.1 := fun h ↦ hne (Fin.ext h)
        have hy₀ : y₀.1 < m + 1 := y₀.2
        have hz : z.1 < m + 1 := z.2
        if h : z.1 < y₀.1 then ⟨z.1, by omega⟩ else ⟨z.1 - 1, by omega⟩
      have hrem_succ : ∀ (y₀ : Fin (m + 1)) (j : Fin m),
          rem y₀ (y₀.succAbove j) (Fin.succAbove_ne y₀ j) = j := by
        intro y₀ j; ext
        have hy₀ : y₀.1 < m + 1 := y₀.2
        have hj : j.1 < m := j.2
        dsimp only [rem, Fin.succAbove]
        split_ifs with h1 h2 h2 <;>
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢ <;> omega
      have hsucc_rem : ∀ (y₀ z : Fin (m + 1)) (hne : z ≠ y₀),
          y₀.succAbove (rem y₀ z hne) = z := by
        intro y₀ z hne; ext
        have hv : z.1 ≠ y₀.1 := fun h ↦ hne (Fin.ext h)
        have hy₀ : y₀.1 < m + 1 := y₀.2
        have hz : z.1 < m + 1 := z.2
        dsimp only [rem, Fin.succAbove]
        split_ifs with h1 h2 h2 <;>
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2 ⊢ <;> omega
      have hne_last : ∀ (rk : {rk : Fin (n + 1) → Fin (m + 1) // Function.Surjective rk}),
          ¬ P rk → ∀ i : Fin n, rk.1 i.castSucc ≠ rk.1 (Fin.last n) := by
        intro rk hnot i heq; apply hnot; intro z
        obtain ⟨w, hw⟩ := rk.2 z
        revert hw
        refine Fin.lastCases ?_ (fun j ↦ ?_) w
        · intro hw; exact ⟨i, heq.trans hw⟩
        · intro hw; exact ⟨j, hw⟩
      let e₁ : {rk // P rk} ≃
          {rk₀ : Fin n → Fin (m + 1) // Function.Surjective rk₀} × Fin (m + 1) :=
        { toFun := fun rk ↦ (⟨fun i ↦ rk.1.1 i.castSucc, rk.2⟩, rk.1.1 (Fin.last n))
          invFun := fun ⟨rk₀, y⟩ ↦
            ⟨⟨Fin.snoc rk₀.1 y, fun z ↦ by
              obtain ⟨i, hi⟩ := rk₀.2 z; exact ⟨i.castSucc, by simpa using hi⟩⟩,
              by simpa [P] using rk₀.2⟩
          left_inv := fun rk ↦ by
            apply Subtype.ext; apply Subtype.ext; ext x
            refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp
          right_inv := fun ⟨rk₀, y⟩ ↦ by ext <;> simp }
      let e₂ : {rk // ¬ P rk} ≃
          Fin (m + 1) × {rk' : Fin n → Fin m // Function.Surjective rk'} :=
        { toFun := fun rk ↦
            ⟨rk.1.1 (Fin.last n),
              ⟨fun i ↦ rem (rk.1.1 (Fin.last n)) (rk.1.1 i.castSucc) (hne_last rk.1 rk.2 i),
                fun j ↦ by
                  obtain ⟨x, hx⟩ := rk.1.2 ((rk.1.1 (Fin.last n)).succAbove j)
                  revert hx
                  refine Fin.lastCases ?_ (fun i ↦ ?_) x
                  · intro hx; exact absurd hx (Fin.succAbove_ne _ j).symm
                  · intro hx; exact ⟨i, by
                      have hne := hne_last rk.1 rk.2 i
                      have h1 : rem (rk.1.1 (Fin.last n)) (rk.1.1 i.castSucc) hne =
                          rem (rk.1.1 (Fin.last n)) ((rk.1.1 (Fin.last n)).succAbove j)
                            (Fin.succAbove_ne _ j) := by
                        congr 1
                      exact h1.trans (hrem_succ _ j)⟩⟩⟩
          invFun := fun ⟨y₀, rk'⟩ ↦
            ⟨⟨Fin.snoc (fun i ↦ y₀.succAbove (rk'.1 i)) y₀, fun z ↦ by
              by_cases hz : z = y₀
              · exact ⟨Fin.last n, by simp [hz]⟩
              · obtain ⟨i, hi⟩ := rk'.2 (rem y₀ z hz)
                exact ⟨i.castSucc, by simp [hi, hsucc_rem y₀ z hz]⟩⟩,
              fun hsurj ↦ by
                obtain ⟨i, hi⟩ := hsurj y₀
                simp only [Fin.snoc_castSucc] at hi
                exact Fin.succAbove_ne y₀ (rk'.1 i) hi⟩
          left_inv := fun rk ↦ by
            apply Subtype.ext; apply Subtype.ext; ext x
            refine Fin.lastCases ?_ (fun i ↦ ?_) x
            · simp
            · simp [hsucc_rem]
          right_inv := fun ⟨y₀, rk'⟩ ↦ by
            ext
            · simp
            · simp only [Fin.snoc_castSucc, Fin.snoc_last, hrem_succ] }
      rw [hsplit, Fintype.card_congr e₁, Fintype.card_congr e₂, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, ih (m + 1), ih m,
        Nat.factorial_succ, Nat.stirlingSecond_succ_succ]
      ring

private lemma natCard_tightFuzzyClass₀_eq_f₀Formula {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    Nat.card (TightFuzzyClass₀ a (Fin n)) = f₀Formula k n := by
  rw [f₀Formula_def, Nat.card_congr (tightFuzzyClass₀EquivCode₀ a),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  simp only [hr, ↓reduceDIte, Fintype.card_prod, card_surjective_fin, card_monotone_fin]
  ring

/-- **Equation (6)** (`equation:6`, line 155): the number `F_{n,0}(k)` of equivalence classes
of tight fuzzy subsets of `Fin n` excluding both boundary points `0` and `1` equals
`f₀Formula k n = ∑_{r=0}^n \binom{k+r}{r} r! S(n, r)`. -/
theorem tightCard₀_eq_f₀Formula {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₀ a n = f₀Formula k n := by
  rw [tightCard₀_def]
  exact natCard_tightFuzzyClass₀_eq_f₀Formula a n

end InteriorCounting

end Papers.arxiv_2406_16951
