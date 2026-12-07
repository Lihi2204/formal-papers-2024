module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v3), https://arxiv.org/abs/2405.20006v3. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import Papers.arxiv_2405_20006.ThreeDimSWIFTTracer

/-!
# Three-Dimensional SWIFT on the Charney–Phillips Vertically-Shifted Grid

This module formalizes Section 5.2 of Bendall & Kent
(`arXiv:2405.20006v3`): conservative, consistent, and arbitrary-Courant monotonic three-dimensional
SWIFT tracer transport when the tracer mixing ratio is vertically staggered from the fluid density
on a Charney–Phillips grid, using a vertically-shifted mesh with half-depth boundary layers and
identity tracer remapping.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `cpHalfSplit`, `cpShiftedVol`, `cpRemapMass`, `cpRemapDensity`, `cpRemapTracer`,
  `cpRemapVertFlux`: Charney–Phillips shifted-grid volume partition, density and vertical flux
  remapping, and identity tracer remapping.
* `sum_cpShiftedVol_eq_sum_primary`, `sum_cpRemapDensity_mul_vol_eq`, `cpRemapDensity_const`,
  `cpRemapDensity_pos`, `cpRemapDensity_mem_Icc`, `cpRemapDensity_commutes_transport`: exact column
  volume/mass conservation, constant preservation, extremum bounds, and commutation with primary
  finite-volume density updates.
* `cpSwift3DTracerMassStep`, `cpSwift3DTracerMixStep`, `cpSwift3DTracerMassStep_conservation`,
  `cpSwift3DTracerMixStep_const`, `cpSwift3DTracerMixStep_mem_Icc`,
  `cpSwift3DTracerMixStep_ppmLimited_mem_Icc`, `cpSwift3DTracerMixStep_ppmLimited_nonneg`,
  `cpSwift3D_largeCourant_c2_nonvacuity`: full 3D Charney–Phillips staggered SWIFT tracer transport,
  global shifted mass conservation, consistency, arbitrary-Courant monotonicity and positivity, and
  a concrete `c = 2 > 1` non-vacuity witness.

## Source correspondence

* Section 5.2 (`sec:charney-phillips`): `cpShiftedVol`, `cpRemapDensity`, `cpRemapTracer`,
  `cpRemapVertFlux`, `cpRemapDensity_commutes_transport`, `cpSwift3DTracerMassStep`,
  `cpSwift3DTracerMixStep`, `cpSwift3DTracerMassStep_conservation`,
  `cpSwift3DTracerMixStep_const`, `cpSwift3DTracerMixStep_ppmLimited_mem_Icc`,
  `cpSwift3DTracerMixStep_ppmLimited_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open Finset

/-! ## 1. The Charney–Phillips Vertically-Shifted Grid (Section 5.2) -/
section CharneyPhillips

/-- Half-cell vertical averaging operator mapping `Nz` primary layers to `Nz + 1` shifted layers,
with half-layers at the bottom (`k = 0`) and top (`k = Nz`) boundaries. -/
noncomputable def cpHalfSplit {Nz : ℕ} (a : Fin Nz → ℝ) (k : Fin (Nz + 1)) : ℝ :=
  (if hk0 : 0 < k.val then (1 / 2) * a ⟨k.val - 1, by omega⟩ else 0) +
  (if hkN : k.val < Nz then (1 / 2) * a ⟨k.val, hkN⟩ else 0)

@[simp, grind =] lemma cpHalfSplit_def {Nz : ℕ} (a : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpHalfSplit a k =
      (if hk0 : 0 < k.val then (1 / 2) * a ⟨k.val - 1, by omega⟩ else 0) +
      (if hkN : k.val < Nz then (1 / 2) * a ⟨k.val, hkN⟩ else 0) := rfl

lemma cpHalfSplit_add {Nz : ℕ} (a b : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpHalfSplit (fun l ↦ a l + b l) k = cpHalfSplit a k + cpHalfSplit b k := by
  rw [cpHalfSplit_def, cpHalfSplit_def, cpHalfSplit_def]; split_ifs <;> ring

lemma cpHalfSplit_sub {Nz : ℕ} (a b : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpHalfSplit (fun l ↦ a l - b l) k = cpHalfSplit a k - cpHalfSplit b k := by
  rw [cpHalfSplit_def, cpHalfSplit_def, cpHalfSplit_def]; split_ifs <;> ring

lemma cpHalfSplit_smul {Nz : ℕ} (c : ℝ) (a : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpHalfSplit (fun l ↦ c * a l) k = c * cpHalfSplit a k := by
  rw [cpHalfSplit_def, cpHalfSplit_def]; split_ifs <;> ring

lemma cpHalfSplit_pos {Nz : ℕ} (hNz : 0 < Nz) {a : Fin Nz → ℝ} (ha : ∀ l, 0 < a l)
    (k : Fin (Nz + 1)) : 0 < cpHalfSplit a k := by
  rw [cpHalfSplit_def]
  by_cases hk0 : 0 < k.val <;> by_cases hkN : k.val < Nz
  · rw [dite_eq_left hk0, dite_eq_left hkN]
    linarith [ha ⟨k.val - 1, by omega⟩, ha ⟨k.val, hkN⟩]
  · rw [dite_eq_left hk0, dite_eq_right hkN]
    linarith [ha ⟨k.val - 1, by omega⟩]
  · rw [dite_eq_right hk0, dite_eq_left hkN]
    linarith [ha ⟨k.val, hkN⟩]
  · omega

lemma sum_cpHalfSplit {Nz : ℕ} (a : Fin Nz → ℝ) :
    ∑ k : Fin (Nz + 1), cpHalfSplit a k = ∑ l : Fin Nz, a l := by
  simp only [cpHalfSplit_def]; rw [Finset.sum_add_distrib]
  have h1 : (∑ k : Fin (Nz + 1),
      if hk0 : 0 < k.val then (1 / 2) * a ⟨k.val - 1, by omega⟩ else 0) =
      ∑ l : Fin Nz, (1 / 2) * a l := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos, Nat.add_sub_cancel, Fin.eta]
  have h2 : (∑ k : Fin (Nz + 1), if hkN : k.val < Nz then (1 / 2) * a ⟨k.val, hkN⟩ else 0) =
      ∑ l : Fin Nz, (1 / 2) * a l := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, add_zero]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Vertically-shifted Charney–Phillips cell volume `\widetilde{V}_k` for `k : Fin (Nz + 1)`. -/
noncomputable def cpShiftedVol {Nz : ℕ} (V : Fin Nz → ℝ) (k : Fin (Nz + 1)) : ℝ :=
  cpHalfSplit V k

/-- Vertically-shifted dry mass `\widetilde{\rho}_k \widetilde{V}_k` remapped from primary cells. -/
noncomputable def cpRemapMass {Nz : ℕ} (ρ V : Fin Nz → ℝ) (k : Fin (Nz + 1)) : ℝ :=
  cpHalfSplit (fun l ↦ ρ l * V l) k

/-- Vertically-shifted dry density `\widetilde{\rho}_k = \widetilde{M}_k / \widetilde{V}_k`. -/
noncomputable def cpRemapDensity {Nz : ℕ} (ρ V : Fin Nz → ℝ) (k : Fin (Nz + 1)) : ℝ :=
  cpRemapMass ρ V k / cpShiftedVol V k

/-- Identity remapping between Charney–Phillips staggered primary facet mixing ratios and shifted
cell-centre mixing ratios, avoiding boundary interpolation/extrapolation extrema. -/
def cpRemapTracer {Nz : ℕ} (m : Fin (Nz + 1) → ℝ) (k : Fin (Nz + 1)) : ℝ := m k

@[simp, grind =] lemma cpShiftedVol_def {Nz : ℕ} (V : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpShiftedVol V k = cpHalfSplit V k := rfl

@[simp, grind =] lemma cpRemapMass_def {Nz : ℕ} (ρ V : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpRemapMass ρ V k = cpHalfSplit (fun l ↦ ρ l * V l) k := rfl

@[simp, grind =] lemma cpRemapDensity_def {Nz : ℕ} (ρ V : Fin Nz → ℝ) (k : Fin (Nz + 1)) :
    cpRemapDensity ρ V k = cpRemapMass ρ V k / cpShiftedVol V k := rfl

@[simp, grind =] lemma cpRemapTracer_def {Nz : ℕ} (m : Fin (Nz + 1) → ℝ) (k : Fin (Nz + 1)) :
    cpRemapTracer m k = m k := rfl

lemma cpShiftedVol_zero {Nz : ℕ} (hNz : 0 < Nz) (V : Fin Nz → ℝ) :
    cpShiftedVol V ⟨0, by omega⟩ = (1 / 2) * V ⟨0, hNz⟩ := by
  simp [cpShiftedVol_def, cpHalfSplit_def, hNz]

lemma cpShiftedVol_last {Nz : ℕ} (hNz : 0 < Nz) (V : Fin Nz → ℝ) :
    cpShiftedVol V ⟨Nz, by omega⟩ = (1 / 2) * V ⟨Nz - 1, by omega⟩ := by
  simp [cpShiftedVol_def, cpHalfSplit_def, hNz]

lemma cpShiftedVol_interior {Nz : ℕ} (V : Fin Nz → ℝ) (k : Fin (Nz + 1))
    (hk0 : 0 < k.val) (hkN : k.val < Nz) :
    cpShiftedVol V k = (1 / 2) * V ⟨k.val - 1, by omega⟩ + (1 / 2) * V ⟨k.val, hkN⟩ := by
  simp [cpShiftedVol_def, cpHalfSplit_def, hk0, hkN]

theorem cpShiftedVol_pos {Nz : ℕ} (hNz : 0 < Nz) {V : Fin Nz → ℝ} (hV : ∀ l, 0 < V l)
    (k : Fin (Nz + 1)) : 0 < cpShiftedVol V k :=
  cpHalfSplit_pos hNz hV k

/-- Exact column volume conservation between the primary mesh and the shifted mesh. -/
theorem sum_cpShiftedVol_eq_sum_primary {Nz : ℕ} (V : Fin Nz → ℝ) :
    ∑ k : Fin (Nz + 1), cpShiftedVol V k = ∑ l : Fin Nz, V l :=
  sum_cpHalfSplit V

/-- Exact column dry-mass conservation under primary-to-shifted density remapping. -/
theorem sum_cpRemapDensity_mul_vol_eq {Nz : ℕ} (hNz : 0 < Nz) (ρ : Fin Nz → ℝ)
    {V : Fin Nz → ℝ} (hV : ∀ l, 0 < V l) :
    ∑ k : Fin (Nz + 1), cpRemapDensity ρ V k * cpShiftedVol V k = ∑ l : Fin Nz, ρ l * V l := by
  have hmul : ∀ k : Fin (Nz + 1),
      cpRemapDensity ρ V k * cpShiftedVol V k = cpRemapMass ρ V k := fun k ↦
    div_mul_cancel₀ _ (cpShiftedVol_pos hNz hV k).ne'
  simp_rw [hmul, cpRemapMass_def]; exact sum_cpHalfSplit _

/-- Constant density preservation under Charney–Phillips remapping. -/
theorem cpRemapDensity_const {Nz : ℕ} (hNz : 0 < Nz) (K : ℝ) {V : Fin Nz → ℝ}
    (hV : ∀ l, 0 < V l) (k : Fin (Nz + 1)) :
    cpRemapDensity (fun _ ↦ K) V k = K := by
  rw [cpRemapDensity_def, cpRemapMass_def, cpHalfSplit_smul, ← cpShiftedVol_def,
    mul_div_cancel_right₀ _ (cpShiftedVol_pos hNz hV k).ne']

/-- Positivity preservation of Charney–Phillips density remapping. -/
theorem cpRemapDensity_pos {Nz : ℕ} (hNz : 0 < Nz) {ρ V : Fin Nz → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hV : ∀ l, 0 < V l) (k : Fin (Nz + 1)) :
    0 < cpRemapDensity ρ V k :=
  div_pos (cpHalfSplit_pos hNz (fun l ↦ mul_pos (hρ l) (hV l)) k) (cpShiftedVol_pos hNz hV k)

/-- Extremum bounds (`\rho_{\min} \le \widetilde{\rho}_k \le \rho_{\max}`) for Charney–Phillips
density remapping. -/
theorem cpRemapDensity_mem_Icc {Nz : ℕ} (hNz : 0 < Nz) {ρ V : Fin Nz → ℝ} {ρMin ρMax : ℝ}
    (hρ : ∀ l, ρMin ≤ ρ l ∧ ρ l ≤ ρMax) (hV : ∀ l, 0 < V l) (k : Fin (Nz + 1)) :
    ρMin ≤ cpRemapDensity ρ V k ∧ cpRemapDensity ρ V k ≤ ρMax := by
  have hVk := cpShiftedVol_pos hNz hV k
  have hmass_lo : ρMin * cpShiftedVol V k ≤ cpRemapMass ρ V k := by
    rw [cpShiftedVol_def, cpRemapMass_def, ← cpHalfSplit_smul, cpHalfSplit_def, cpHalfSplit_def]
    by_cases hk0 : 0 < k.val <;> by_cases hkN : k.val < Nz
    · rw [dite_eq_left hk0, dite_eq_left hkN, dite_eq_left hk0, dite_eq_left hkN]
      have h1 := mul_le_mul_of_nonneg_right (hρ ⟨k.val - 1, by omega⟩).1
        (hV ⟨k.val - 1, by omega⟩).le
      have h2 := mul_le_mul_of_nonneg_right (hρ ⟨k.val, hkN⟩).1 (hV ⟨k.val, hkN⟩).le
      linarith
    · rw [dite_eq_left hk0, dite_eq_right hkN, dite_eq_left hk0, dite_eq_right hkN]
      have h1 := mul_le_mul_of_nonneg_right (hρ ⟨k.val - 1, by omega⟩).1
        (hV ⟨k.val - 1, by omega⟩).le
      linarith
    · rw [dite_eq_right hk0, dite_eq_left hkN, dite_eq_right hk0, dite_eq_left hkN]
      have h2 := mul_le_mul_of_nonneg_right (hρ ⟨k.val, hkN⟩).1 (hV ⟨k.val, hkN⟩).le
      linarith
    · rw [dite_eq_right hk0, dite_eq_right hkN, dite_eq_right hk0, dite_eq_right hkN]
  have hmass_hi : cpRemapMass ρ V k ≤ ρMax * cpShiftedVol V k := by
    rw [cpShiftedVol_def, cpRemapMass_def, ← cpHalfSplit_smul, cpHalfSplit_def, cpHalfSplit_def]
    by_cases hk0 : 0 < k.val <;> by_cases hkN : k.val < Nz
    · rw [dite_eq_left hk0, dite_eq_left hkN, dite_eq_left hk0, dite_eq_left hkN]
      have h1 := mul_le_mul_of_nonneg_right (hρ ⟨k.val - 1, by omega⟩).2
        (hV ⟨k.val - 1, by omega⟩).le
      have h2 := mul_le_mul_of_nonneg_right (hρ ⟨k.val, hkN⟩).2 (hV ⟨k.val, hkN⟩).le
      linarith
    · rw [dite_eq_left hk0, dite_eq_right hkN, dite_eq_left hk0, dite_eq_right hkN]
      have h1 := mul_le_mul_of_nonneg_right (hρ ⟨k.val - 1, by omega⟩).2
        (hV ⟨k.val - 1, by omega⟩).le
      linarith
    · rw [dite_eq_right hk0, dite_eq_left hkN, dite_eq_right hk0, dite_eq_left hkN]
      have h2 := mul_le_mul_of_nonneg_right (hρ ⟨k.val, hkN⟩).2 (hV ⟨k.val, hkN⟩).le
      linarith
    · rw [dite_eq_right hk0, dite_eq_right hkN, dite_eq_right hk0, dite_eq_right hkN]
  exact ⟨(le_div_iff₀ hVk).2 hmass_lo, (div_le_iff₀ hVk).2 hmass_hi⟩

/-- Remapped vertical dry-mass rate `\widetilde{\Phi}^z` on the `Nz + 2` horizontal interfaces of
the shifted column, vanishing at the rigid bottom (`f = 0`) and top (`f = Nz + 1`) boundaries. -/
noncomputable def cpRemapVertFlux {Nz : ℕ} (PhiZ : Fin (Nz + 1) → ℝ) (f : Fin (Nz + 2)) : ℝ :=
  if hf : 0 < f.val ∧ f.val ≤ Nz then
    (1 / 2) * PhiZ ⟨f.val - 1, by omega⟩ + (1 / 2) * PhiZ ⟨f.val, by omega⟩
  else 0

@[simp, grind =] lemma cpRemapVertFlux_def {Nz : ℕ} (PhiZ : Fin (Nz + 1) → ℝ)
    (f : Fin (Nz + 2)) :
    cpRemapVertFlux PhiZ f =
      if hf : 0 < f.val ∧ f.val ≤ Nz then
        (1 / 2) * PhiZ ⟨f.val - 1, by omega⟩ + (1 / 2) * PhiZ ⟨f.val, by omega⟩
      else 0 := rfl

lemma cpHalfSplit_vertDiff {Nz : ℕ} (hNz : 0 < Nz) (PhiZ : Fin (Nz + 1) → ℝ)
    (h0 : PhiZ ⟨0, by omega⟩ = 0) (hN : PhiZ ⟨Nz, by omega⟩ = 0) (k : Fin (Nz + 1)) :
    cpHalfSplit (fun l : Fin Nz ↦ PhiZ ⟨l.val + 1, by omega⟩ - PhiZ ⟨l.val, by omega⟩) k =
      cpRemapVertFlux PhiZ ⟨k.val + 1, by omega⟩ - cpRemapVertFlux PhiZ ⟨k.val, by omega⟩ := by
  rw [cpHalfSplit_def, cpRemapVertFlux_def, cpRemapVertFlux_def]
  by_cases hk0 : k.val = 0
  · have hpos : ¬ (0 < k.val) := by omega
    have hlt : k.val < Nz := by omega
    have hf1 : 0 < k.val + 1 ∧ k.val + 1 ≤ Nz := by omega
    have hf0 : ¬ (0 < k.val ∧ k.val ≤ Nz) := by omega
    rw [dite_eq_right hpos, dite_eq_left hlt, dite_eq_left hf1, dite_eq_right hf0]
    have e0 : (⟨k.val, by omega⟩ : Fin (Nz + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have e0' : (⟨k.val + 1 - 1, by omega⟩ : Fin (Nz + 1)) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [e0, e0', h0]; ring
  · by_cases hkN : k.val < Nz
    · have hpos : 0 < k.val := by omega
      have hf1 : 0 < k.val + 1 ∧ k.val + 1 ≤ Nz := by omega
      have hf0 : 0 < k.val ∧ k.val ≤ Nz := by omega
      rw [dite_eq_left hpos, dite_eq_left hkN, dite_eq_left hf1, dite_eq_left hf0]
      have e1 : (⟨k.val - 1 + 1, by omega⟩ : Fin (Nz + 1)) = ⟨k.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have e2 : (⟨k.val + 1 - 1, by omega⟩ : Fin (Nz + 1)) = ⟨k.val, by omega⟩ :=
        Fin.ext (Nat.add_sub_cancel k.val 1)
      rw [e1, e2]; ring
    · have hk_eq : k.val = Nz := by omega
      have hpos : 0 < k.val := by omega
      have hf1 : ¬ (0 < k.val + 1 ∧ k.val + 1 ≤ Nz) := by omega
      have hf0 : 0 < k.val ∧ k.val ≤ Nz := by omega
      rw [dite_eq_left hpos, dite_eq_right hkN, dite_eq_right hf1, dite_eq_left hf0]
      have eN : (⟨k.val - 1 + 1, by omega⟩ : Fin (Nz + 1)) = ⟨Nz, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have eN' : (⟨k.val, by omega⟩ : Fin (Nz + 1)) = ⟨Nz, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [eN, eN', hN]; ring

/-- Exact commutation of primary finite-volume density transport and primary-to-shifted density
remapping: under rigid-lid vertical boundary fluxes `PhiZ 0 = 0` and `PhiZ Nz = 0`, remapping the
updated primary density equals updating the remapped shifted density with the remapped horizontal
and vertical dry-mass fluxes. -/
theorem cpRemapDensity_commutes_transport {Nz : ℕ} (hNz : 0 < Nz)
    {ρ ρNext horizOut V : Fin Nz → ℝ} {PhiZ : Fin (Nz + 1) → ℝ} {dt : ℝ}
    (hV : ∀ l, 0 < V l)
    (h0 : PhiZ ⟨0, by omega⟩ = 0) (hN : PhiZ ⟨Nz, by omega⟩ = 0)
    (hUpdate : ∀ l : Fin Nz,
      ρNext l = ρ l - dt * (horizOut l +
        (PhiZ ⟨l.val + 1, by omega⟩ - PhiZ ⟨l.val, by omega⟩)) / V l)
    (k : Fin (Nz + 1)) :
    cpRemapDensity ρNext V k =
      cpRemapDensity ρ V k -
        dt * (cpHalfSplit horizOut k +
          (cpRemapVertFlux PhiZ ⟨k.val + 1, by omega⟩ - cpRemapVertFlux PhiZ ⟨k.val, by omega⟩)) /
          cpShiftedVol V k := by
  have hmass_l : ∀ l : Fin Nz,
      ρNext l * V l = ρ l * V l -
        dt * (horizOut l + (PhiZ ⟨l.val + 1, by omega⟩ - PhiZ ⟨l.val, by omega⟩)) := fun l ↦ by
    rw [hUpdate l, sub_mul, div_mul_cancel₀ _ (hV l).ne']
  have hmass_k : cpRemapMass ρNext V k = cpRemapMass ρ V k -
      dt * (cpHalfSplit horizOut k +
        (cpRemapVertFlux PhiZ ⟨k.val + 1, by omega⟩ - cpRemapVertFlux PhiZ ⟨k.val, by omega⟩)) := by
    rw [cpRemapMass_def, funext hmass_l, cpHalfSplit_sub, cpHalfSplit_smul, cpHalfSplit_add,
      cpHalfSplit_vertDiff hNz PhiZ h0 hN k, ← cpRemapMass_def]
  rw [cpRemapDensity_def, cpRemapDensity_def, hmass_k, sub_div]

/-! ### Full 3D Charney–Phillips Staggered SWIFT Tracer Transport -/

/-- Horizontal `(Nx, Ny)`-periodicity of a 3D vertical-column field `ℤ → ℤ → α → ℝ`. -/
def IsHorizPeriodicCol {α : Type*} (Nx Ny : ℕ) (f : ℤ → ℤ → α → ℝ) : Prop :=
  (∀ i j a, f (i + (Nx : ℤ)) j a = f i j a) ∧ (∀ i j a, f i (j + (Ny : ℤ)) a = f i j a)

@[simp, grind =] lemma isHorizPeriodicCol_def {α : Type*} (Nx Ny : ℕ) (f : ℤ → ℤ → α → ℝ) :
    IsHorizPeriodicCol Nx Ny f ↔
      (∀ i j a, f (i + (Nx : ℤ)) j a = f i j a) ∧
        (∀ i j a, f i (j + (Ny : ℤ)) a = f i j a) := Iff.rfl

private lemma periodic1D_mod_eq {N : ℕ} {g : ℤ → ℝ}
    (hg : ∀ i : ℤ, g (i + (N : ℤ)) = g i) (i : ℤ) : g i = g (i % (N : ℤ)) := by
  have hmul : ∀ n : ℤ, ∀ x : ℤ, g (x + n * (N : ℤ)) = g x := by
    intro n; refine Int.induction_on n (fun x ↦ by simp) (fun m ih x ↦ ?_) (fun m ih x ↦ ?_)
    · rw [show x + ((m : ℤ) + 1) * (N : ℤ) = (x + (m : ℤ) * (N : ℤ)) + (N : ℤ) by ring, hg, ih]
    · have h1 := hg (x + (-(m : ℤ) - 1) * (N : ℤ))
      rw [show x + (-(m : ℤ) - 1) * (N : ℤ) + (N : ℤ) = x + (-(m : ℤ)) * (N : ℤ) by ring,
        ih] at h1
      exact h1.symm
  conv_lhs => rw [← Int.emod_add_mul_ediv i (N : ℤ)]
  rw [mul_comm (N : ℤ), hmul]

/-- Zero-flux boundary 3D embedding of shifted density `cpRemapDensity` onto `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedDensity {Nz : ℕ} (ρ V : ℤ → ℤ → Fin Nz → ℝ) (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then
    cpRemapDensity (ρ i j) (V i j) ⟨r.toNat, by omega⟩
  else 1

/-- Zero-flux boundary 3D embedding of shifted cell volume `cpShiftedVol` onto `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedVol {Nz : ℕ} (V : ℤ → ℤ → Fin Nz → ℝ) (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then cpShiftedVol (V i j) ⟨r.toNat, by omega⟩ else 1

/-- Zero-flux boundary 3D embedding of shifted horizontal facet areas onto `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedHorizArea {Nz : ℕ} (S : ℤ → ℤ → Fin Nz → ℝ) (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then cpHalfSplit (S i j) ⟨r.toNat, by omega⟩ else 1

/-- Zero-flux boundary 3D embedding of shifted horizontal dry-mass fluxes onto `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedHorizFlux {Nz : ℕ} (F S : ℤ → ℤ → Fin Nz → ℝ) (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then
    cpHalfSplit (fun l ↦ F i j l * S i j l) ⟨r.toNat, by omega⟩ /
      cpHalfSplit (S i j) ⟨r.toNat, by omega⟩
  else 0

/-- Shifted vertical facet areas at primary cell midpoints on `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedVertArea {Nz : ℕ} (Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ) (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < (Nz : ℤ) then
    (1 / 2) * Sz i j ⟨r.toNat, by omega⟩ + (1 / 2) * Sz i j ⟨r.toNat + 1, by omega⟩
  else 1

/-- Zero-flux boundary 3D embedding of shifted vertical dry-mass fluxes onto `ℤ × ℤ × ℤ`. -/
noncomputable def cpEmbedVertFlux {Nz : ℕ} (Fz Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (i j r : ℤ) : ℝ :=
  if hr : 0 ≤ r ∧ r < (Nz : ℤ) then
    cpRemapVertFlux (fun f ↦ Fz i j f * Sz i j f) ⟨r.toNat + 1, by omega⟩ /
      cpEmbedVertArea Sz i j r
  else 0

/-- Clamped 3D embedding of a Charney–Phillips staggered tracer `m : ℤ → ℤ → Fin (Nz + 1) → ℝ`. -/
def cpEmbedTracer {Nz : ℕ} (m : ℤ → ℤ → Fin (Nz + 1) → ℝ) (i j r : ℤ) : ℝ :=
  m i j ⟨if r < 0 then 0 else if r ≤ (Nz : ℤ) then r.toNat else Nz, by split_ifs <;> omega⟩

/-- Full-step 3D Charney–Phillips staggered SWIFT tracer mass update `\widetilde{(\rho m)}^{n+1}`
on shifted level `k : Fin (Nz + 1)`. -/
noncomputable def cpSwift3DTracerMassStep {Nz : ℕ} (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY : ℤ → ℤ → Fin Nz → ℝ) (m : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Fx Fy : ℤ → ℤ → Fin Nz → ℝ) (Fz1 Fz2 : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Sx Sy : ℤ → ℤ → Fin Nz → ℝ) (Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → Fin Nz → ℝ) (i j : ℤ) (k : Fin (Nz + 1)) : ℝ :=
  swift3DFluxTracerMassStep subgrid
    (cpEmbedDensity ρ V) (cpEmbedDensity ρZ V) (cpEmbedDensity ρX V)
    (cpEmbedDensity ρY V) (cpEmbedDensity ρXY V) (cpEmbedTracer m)
    (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizFlux Fy Sy)
    (cpEmbedVertFlux Fz1 Sz) (cpEmbedVertFlux Fz2 Sz)
    (cpEmbedHorizArea Sx) (cpEmbedHorizArea Sy) (cpEmbedVertArea Sz)
    dt (cpEmbedVol V) i j (k.val : ℤ)

/-- Full-step 3D Charney–Phillips staggered SWIFT tracer mixing ratio update `\widetilde{m}^{n+1}`
on shifted level `k : Fin (Nz + 1)`. -/
noncomputable def cpSwift3DTracerMixStep {Nz : ℕ} (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY ρNext : ℤ → ℤ → Fin Nz → ℝ) (m : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Fx Fy : ℤ → ℤ → Fin Nz → ℝ) (Fz1 Fz2 : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Sx Sy : ℤ → ℤ → Fin Nz → ℝ) (Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → Fin Nz → ℝ) (i j : ℤ) (k : Fin (Nz + 1)) : ℝ :=
  swift3DFluxTracerMixStep subgrid
    (cpEmbedDensity ρ V) (cpEmbedDensity ρZ V) (cpEmbedDensity ρX V)
    (cpEmbedDensity ρY V) (cpEmbedDensity ρXY V) (cpEmbedDensity ρNext V) (cpEmbedTracer m)
    (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizFlux Fy Sy)
    (cpEmbedVertFlux Fz1 Sz) (cpEmbedVertFlux Fz2 Sz)
    (cpEmbedHorizArea Sx) (cpEmbedHorizArea Sy) (cpEmbedVertArea Sz)
    dt (cpEmbedVol V) i j (k.val : ℤ)

@[simp, grind =] lemma cpSwift3DTracerMixStep_def {Nz : ℕ} (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY ρNext : ℤ → ℤ → Fin Nz → ℝ) (m : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Fx Fy : ℤ → ℤ → Fin Nz → ℝ) (Fz1 Fz2 : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (Sx Sy : ℤ → ℤ → Fin Nz → ℝ) (Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → Fin Nz → ℝ) (i j : ℤ) (k : Fin (Nz + 1)) :
    cpSwift3DTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      cpSwift3DTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k /
        cpRemapDensity (ρNext i j) (V i j) k := by
  have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ (Nz : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
  simp only [cpSwift3DTracerMixStep, cpSwift3DTracerMassStep, swift3DFluxTracerMixStep_def,
    cpEmbedDensity, dite_eq_left hk, Int.toNat_natCast, Fin.eta]

private lemma isUniformlyPositive3D_cpEmbedMass {Nx Ny Nz : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hNz : 0 < Nz) {ρ V : ℤ → ℤ → Fin Nz → ℝ}
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_pos : ∀ i j l, 0 < ρ i j l) (hV_pos : ∀ i j l, 0 < V i j l) :
    IsUniformlyPositive3D (fun i j r ↦ cpEmbedDensity ρ V i j r * cpEmbedVol V i j r) := by
  set f : ℤ → ℤ → Fin (Nz + 1) → ℝ := fun i j k ↦ cpRemapMass (ρ i j) (V i j) k
  have hf_pos : ∀ i j k, 0 < f i j k :=
    fun i j k ↦ cpHalfSplit_pos hNz (fun l ↦ mul_pos (hρ_pos i j l) (hV_pos i j l)) k
  have hf_x : ∀ i j k, f (i + (Nx : ℤ)) j k = f i j k := fun i j k ↦ by
    dsimp only [f]; rw [cpRemapMass_def]
    simp only [hρ_per.1, hV_per.1]; rfl
  have hf_y : ∀ i j k, f i (j + (Ny : ℤ)) k = f i j k := fun i j k ↦ by
    dsimp only [f]; rw [cpRemapMass_def]
    simp only [hρ_per.2, hV_per.2]; rfl
  set B : Finset (ℤ × ℤ × Fin (Nz + 1)) :=
    Ico (0 : ℤ) (Nx : ℤ) ×ˢ (Ico (0 : ℤ) (Ny : ℤ) ×ˢ Finset.univ)
  have hBne : B.Nonempty := ⟨(0, (0, ⟨0, by omega⟩)), by
    simp only [B, mem_product, mem_Ico, mem_univ, and_true]
    exact ⟨⟨le_rfl, Nat.cast_pos.2 hNx⟩, ⟨le_rfl, Nat.cast_pos.2 hNy⟩⟩⟩
  set c0 : ℝ := B.inf' hBne (fun p ↦ f p.1 p.2.1 p.2.2)
  have hc0_pos : 0 < c0 := (Finset.lt_inf'_iff hBne).2 fun p _ ↦ hf_pos p.1 p.2.1 p.2.2
  have hf_ge : ∀ i j k, c0 ≤ f i j k := fun i j k ↦ by
    have hx := periodic1D_mod_eq (g := fun p ↦ f p j k) (fun p ↦ hf_x p j k) i
    have hy := periodic1D_mod_eq (g := fun q ↦ f (i % (Nx : ℤ)) q k)
      (fun q ↦ hf_y (i % (Nx : ℤ)) q k) j
    rw [hx, hy]
    have hmem : (i % (Nx : ℤ), (j % (Ny : ℤ), k)) ∈ B := by
      simp only [B, mem_product, mem_Ico, mem_univ, and_true]
      exact ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩,
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
    exact Finset.inf'_le (fun p ↦ f p.1 p.2.1 p.2.2) hmem
  refine ⟨min c0 1, lt_min hc0_pos one_pos, fun i j r ↦ ?_⟩
  dsimp only [cpEmbedDensity, cpEmbedVol]
  by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
  · rw [dite_eq_left hr, dite_eq_left hr, cpRemapDensity_def,
      div_mul_cancel₀ _ (cpShiftedVol_pos hNz (hV_pos i j) ⟨r.toNat, by omega⟩).ne']
    exact le_trans (min_le_left c0 1) (hf_ge i j ⟨r.toNat, by omega⟩)
  · rw [dite_eq_right hr, dite_eq_right hr, one_mul]; exact min_le_right c0 1

private lemma cpEmbedVertFlux_mul_area {Nz : ℕ} {Fz Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ}
    (hSz : ∀ i j f, 0 < Sz i j f) (i j : ℤ) (m : Fin (Nz + 2)) :
    cpEmbedVertFlux Fz Sz i j ((m.val : ℤ) - 1) * cpEmbedVertArea Sz i j ((m.val : ℤ) - 1) =
      cpRemapVertFlux (fun f ↦ Fz i j f * Sz i j f) m := by
  dsimp only [cpEmbedVertFlux, cpEmbedVertArea]
  by_cases hm : 0 < m.val ∧ m.val ≤ Nz
  · have hr : 0 ≤ ((m.val : ℤ) - 1) ∧ ((m.val : ℤ) - 1) < (Nz : ℤ) := by omega
    rw [dite_eq_left hr, dite_eq_left hr]
    have harea_pos : 0 < (1 / 2) * Sz i j ⟨((m.val : ℤ) - 1).toNat, by omega⟩ +
        (1 / 2) * Sz i j ⟨((m.val : ℤ) - 1).toNat + 1, by omega⟩ :=
      by linarith [hSz i j ⟨((m.val : ℤ) - 1).toNat, by omega⟩,
        hSz i j ⟨((m.val : ℤ) - 1).toNat + 1, by omega⟩]
    rw [div_mul_cancel₀ _ harea_pos.ne']
    congr 1
    exact Fin.ext (by dsimp; omega)
  · have hr : ¬ (0 ≤ ((m.val : ℤ) - 1) ∧ ((m.val : ℤ) - 1) < (Nz : ℤ)) := by omega
    rw [dite_eq_right hr, zero_mul, cpRemapVertFlux_def, dite_eq_right hm]

private lemma cpEmbed_continuity_eqs {Nz : ℕ} (hNz : 0 < Nz)
    {ρ ρZ ρX ρY ρXY ρNext Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ} {dt : ℝ}
    (hV : ∀ i j l, 0 < V i j l) (hSx : ∀ i j l, 0 < Sx i j l)
    (hSy : ∀ i j l, 0 < Sy i j l) (hSz : ∀ i j f, 0 < Sz i j f)
    (hFz1_0 : ∀ i j, Fz1 i j ⟨0, by omega⟩ = 0) (hFz1_N : ∀ i j, Fz1 i j ⟨Nz, by omega⟩ = 0)
    (hFz2_0 : ∀ i j, Fz2 i j ⟨0, by omega⟩ = 0) (hFz2_N : ∀ i j, Fz2 i j ⟨Nz, by omega⟩ = 0)
    (hPrimZ : ∀ i j (l : Fin Nz), ρZ i j l = ρ i j l - dt *
      (Fz1 i j ⟨l.val + 1, by omega⟩ * Sz i j ⟨l.val + 1, by omega⟩ -
        Fz1 i j ⟨l.val, by omega⟩ * Sz i j ⟨l.val, by omega⟩) / V i j l)
    (hPrimX : ∀ i j (l : Fin Nz), ρX i j l = ρZ i j l - dt *
      (Fx i j l * Sx i j l - Fx (i - 1) j l * Sx (i - 1) j l) / V i j l)
    (hPrimY : ∀ i j (l : Fin Nz), ρY i j l = ρZ i j l - dt *
      (Fy i j l * Sy i j l - Fy i (j - 1) l * Sy i (j - 1) l) / V i j l)
    (hPrimXY : ∀ i j (l : Fin Nz), ρXY i j l = ρZ i j l -
      dt * (Fx i j l * Sx i j l - Fx (i - 1) j l * Sx (i - 1) j l) / V i j l -
      dt * (Fy i j l * Sy i j l - Fy i (j - 1) l * Sy i (j - 1) l) / V i j l)
    (hPrimNext : ∀ i j (l : Fin Nz), ρNext i j l = ρXY i j l - dt *
      (Fz2 i j ⟨l.val + 1, by omega⟩ * Sz i j ⟨l.val + 1, by omega⟩ -
        Fz2 i j ⟨l.val, by omega⟩ * Sz i j ⟨l.val, by omega⟩) / V i j l) :
    (∀ p q r, cpEmbedDensity ρZ V p q r = cpEmbedDensity ρ V p q r -
      dt * divZ3D (cpEmbedVertFlux Fz1 Sz) (cpEmbedVertArea Sz) (cpEmbedVol V) p q r) ∧
    (∀ p q r, cpEmbedDensity ρX V p q r = cpEmbedDensity ρZ V p q r -
      dt * divX3D (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizArea Sx) (cpEmbedVol V) p q r) ∧
    (∀ p q r, cpEmbedDensity ρY V p q r = cpEmbedDensity ρZ V p q r -
      dt * divY3D (cpEmbedHorizFlux Fy Sy) (cpEmbedHorizArea Sy) (cpEmbedVol V) p q r) ∧
    (∀ p q r, cpEmbedDensity ρXY V p q r = cpEmbedDensity ρZ V p q r -
      dt * divX3D (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizArea Sx) (cpEmbedVol V) p q r -
      dt * divY3D (cpEmbedHorizFlux Fy Sy) (cpEmbedHorizArea Sy) (cpEmbedVol V) p q r) ∧
    (∀ p q r, cpEmbedDensity ρNext V p q r = cpEmbedDensity ρXY V p q r -
      dt * divZ3D (cpEmbedVertFlux Fz2 Sz) (cpEmbedVertArea Sz) (cpEmbedVol V) p q r) := by
  have hdivX : ∀ p q r,
      divX3D (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizArea Sx) (cpEmbedVol V) p q r =
        if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then
          cpHalfSplit (fun l ↦ Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l)
            ⟨r.toNat, by omega⟩ / cpShiftedVol (V p q) ⟨r.toNat, by omega⟩
        else 0 := fun p q r ↦ by
    rw [divX3D_def, div1D_def]
    dsimp only [cpEmbedHorizFlux, cpEmbedHorizArea, cpEmbedVol]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, dite_eq_left hr,
        dite_eq_left hr,
        div_mul_cancel₀ _ (cpHalfSplit_pos hNz (hSx p q) ⟨r.toNat, by omega⟩).ne',
        div_mul_cancel₀ _ (cpHalfSplit_pos hNz (hSx (p - 1) q) ⟨r.toNat, by omega⟩).ne',
        ← cpHalfSplit_sub]
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr, dite_eq_right hr, dite_eq_right hr,
        dite_eq_right hr]; norm_num
  have hdivY : ∀ p q r,
      divY3D (cpEmbedHorizFlux Fy Sy) (cpEmbedHorizArea Sy) (cpEmbedVol V) p q r =
        if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then
          cpHalfSplit (fun l ↦ Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l)
            ⟨r.toNat, by omega⟩ / cpShiftedVol (V p q) ⟨r.toNat, by omega⟩
        else 0 := fun p q r ↦ by
    rw [divY3D_def, div1D_def]
    dsimp only [cpEmbedHorizFlux, cpEmbedHorizArea, cpEmbedVol]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, dite_eq_left hr,
        dite_eq_left hr,
        div_mul_cancel₀ _ (cpHalfSplit_pos hNz (hSy p q) ⟨r.toNat, by omega⟩).ne',
        div_mul_cancel₀ _ (cpHalfSplit_pos hNz (hSy p (q - 1)) ⟨r.toNat, by omega⟩).ne',
        ← cpHalfSplit_sub]
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr, dite_eq_right hr, dite_eq_right hr,
        dite_eq_right hr]; norm_num
  have hdivZ : ∀ (Fz : ℤ → ℤ → Fin (Nz + 1) → ℝ) p q r,
      divZ3D (cpEmbedVertFlux Fz Sz) (cpEmbedVertArea Sz) (cpEmbedVol V) p q r =
        if hr : 0 ≤ r ∧ r ≤ (Nz : ℤ) then
          (cpRemapVertFlux (fun f ↦ Fz p q f * Sz p q f) ⟨r.toNat + 1, by omega⟩ -
            cpRemapVertFlux (fun f ↦ Fz p q f * Sz p q f) ⟨r.toNat, by omega⟩) /
            cpShiftedVol (V p q) ⟨r.toNat, by omega⟩
        else 0 := fun Fz p q r ↦ by
    rw [divZ3D_def, div1D_def]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · have er1 : r = (((⟨r.toNat + 1, by omega⟩ : Fin (Nz + 2)).val : ℤ) - 1) := by simp; omega
      have er0 : r - 1 = (((⟨r.toNat, by omega⟩ : Fin (Nz + 2)).val : ℤ) - 1) := by simp; omega
      rw [dite_eq_left hr]
      conv_lhs =>
        arg 1
        rw [show cpEmbedVertFlux Fz Sz p q r * cpEmbedVertArea Sz p q r =
            cpRemapVertFlux (fun f ↦ Fz p q f * Sz p q f) ⟨r.toNat + 1, by omega⟩ by
              conv_lhs => rw [er1]
              exact cpEmbedVertFlux_mul_area hSz p q ⟨r.toNat + 1, by omega⟩,
          show cpEmbedVertFlux Fz Sz p q (r - 1) * cpEmbedVertArea Sz p q (r - 1) =
            cpRemapVertFlux (fun f ↦ Fz p q f * Sz p q f) ⟨r.toNat, by omega⟩ by
              conv_lhs => rw [er0]
              exact cpEmbedVertFlux_mul_area hSz p q ⟨r.toNat, by omega⟩]
      dsimp only [cpEmbedVol]; rw [dite_eq_left hr]
    · have hr1 : ¬ (0 ≤ r ∧ r < (Nz : ℤ)) := by omega
      have hr2 : ¬ (0 ≤ r - 1 ∧ r - 1 < (Nz : ℤ)) := by omega
      dsimp only [cpEmbedVertFlux, cpEmbedVol]
      rw [dite_eq_right hr1, dite_eq_right hr2, dite_eq_right hr, dite_eq_right hr]; norm_num
  refine ⟨fun p q r ↦ ?_, fun p q r ↦ ?_, fun p q r ↦ ?_, fun p q r ↦ ?_, fun p q r ↦ ?_⟩
  · rw [hdivZ]; dsimp only [cpEmbedDensity]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
      have hcomm := cpRemapDensity_commutes_transport hNz (ρ := ρ p q) (ρNext := ρZ p q)
        (dt := dt) (hV p q)
        (PhiZ := fun f ↦ Fz1 p q f * Sz p q f) (horizOut := fun _ ↦ 0)
        (by rw [hFz1_0, zero_mul]) (by rw [hFz1_N, zero_mul])
        (fun l ↦ by rw [hPrimZ p q l]; ring) ⟨r.toNat, by omega⟩
      have h0s : cpHalfSplit (fun _ : Fin Nz ↦ (0 : ℝ)) ⟨r.toNat, by omega⟩ = 0 := by
        simp [cpHalfSplit_def]
      rw [hcomm, h0s, zero_add, mul_div_assoc]
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; ring
  · rw [hdivX]; dsimp only [cpEmbedDensity]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
      have hcomm := cpRemapDensity_commutes_transport hNz (ρ := ρZ p q) (ρNext := ρX p q)
        (dt := dt) (hV p q) (PhiZ := fun _ ↦ 0)
        (horizOut := fun l ↦ Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l)
        rfl rfl (fun l ↦ by rw [hPrimX p q l]; ring) ⟨r.toNat, by omega⟩
      have h0v : cpRemapVertFlux (fun _ : Fin (Nz + 1) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        ext f; rw [cpRemapVertFlux_def]; split_ifs <;> ring
      rw [hcomm, h0v]; ring
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; ring
  · rw [hdivY]; dsimp only [cpEmbedDensity]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
      have hcomm := cpRemapDensity_commutes_transport hNz (ρ := ρZ p q) (ρNext := ρY p q)
        (dt := dt) (hV p q) (PhiZ := fun _ ↦ 0)
        (horizOut := fun l ↦ Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l)
        rfl rfl (fun l ↦ by rw [hPrimY p q l]; ring) ⟨r.toNat, by omega⟩
      have h0v : cpRemapVertFlux (fun _ : Fin (Nz + 1) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        ext f; rw [cpRemapVertFlux_def]; split_ifs <;> ring
      rw [hcomm, h0v]; ring
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; ring
  · rw [hdivX, hdivY]; dsimp only [cpEmbedDensity]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
      have hcomm := cpRemapDensity_commutes_transport hNz (ρ := ρZ p q) (ρNext := ρXY p q)
        (dt := dt) (hV p q) (PhiZ := fun _ ↦ 0)
        (horizOut := fun l ↦ (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) +
          (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l))
        rfl rfl (fun l ↦ by rw [hPrimXY p q l]; ring) ⟨r.toNat, by omega⟩
      have h0v : cpRemapVertFlux (fun _ : Fin (Nz + 1) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        ext f; rw [cpRemapVertFlux_def]; split_ifs <;> ring
      rw [hcomm, cpHalfSplit_add, h0v]; ring
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; ring
  · rw [hdivZ]; dsimp only [cpEmbedDensity]
    by_cases hr : 0 ≤ r ∧ r ≤ (Nz : ℤ)
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
      have hcomm := cpRemapDensity_commutes_transport hNz (ρ := ρXY p q) (ρNext := ρNext p q)
        (dt := dt) (hV p q)
        (PhiZ := fun f ↦ Fz2 p q f * Sz p q f) (horizOut := fun _ ↦ 0)
        (by rw [hFz2_0, zero_mul]) (by rw [hFz2_N, zero_mul])
        (fun l ↦ by rw [hPrimNext p q l]; ring) ⟨r.toNat, by omega⟩
      have h0s : cpHalfSplit (fun _ : Fin Nz ↦ (0 : ℝ)) ⟨r.toNat, by omega⟩ = 0 := by
        simp [cpHalfSplit_def]
      rw [hcomm, h0s, zero_add, mul_div_assoc]
    · rw [dite_eq_right hr, dite_eq_right hr, dite_eq_right hr]; ring

/-- Global shifted tracer mass conservation for 3D Charney–Phillips staggered SWIFT over
`[0, Nx) × [0, Ny) × Fin (Nz + 1)` on a horizontally-periodic mesh. -/
theorem cpSwift3DTracerMassStep_conservation {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {Nx Ny Nz : ℕ}
    {ρ ρZ ρX ρY ρXY Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {m : ℤ → ℤ → Fin (Nz + 1) → ℝ} {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ} {dt : ℝ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hρ : IsHorizPeriodicCol Nx Ny ρ) (hρZ : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX : IsHorizPeriodicCol Nx Ny ρX) (hρY : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY : IsHorizPeriodicCol Nx Ny ρXY) (hm : IsHorizPeriodicCol Nx Ny m)
    (hFx : IsHorizPeriodicCol Nx Ny Fx) (hFy : IsHorizPeriodicCol Nx Ny Fy)
    (hFz1 : IsHorizPeriodicCol Nx Ny Fz1)
    (hSx : IsHorizPeriodicCol Nx Ny Sx) (hSy : IsHorizPeriodicCol Nx Ny Sy)
    (hSz : IsHorizPeriodicCol Nx Ny Sz) (hV : IsHorizPeriodicCol Nx Ny V)
    (hV_pos : ∀ i j l, 0 < V i j l)
    (hρ_pos : ∀ i j l, 0 < ρ i j l) (hρXY_pos : ∀ i j l, 0 < ρXY i j l) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k : Fin (Nz + 1),
      cpShiftedVol (V i j) k *
        cpSwift3DTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k : Fin (Nz + 1),
      cpShiftedVol (V i j) k * (cpRemapDensity (ρ i j) (V i j) k * m i j k) := by
  have hρV := isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρ hV hρ_pos hV_pos
  have hρXYV := isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρXY hV hρXY_pos hV_pos
  have hpD : ∀ {q : ℤ → ℤ → Fin Nz → ℝ}, IsHorizPeriodicCol Nx Ny q →
      IsHorizPeriodic3D Nx Ny (cpEmbedDensity q V) := fun {q} hq ↦
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedDensity]
      rw [show q (i + (Nx : ℤ)) j = q i j from funext (hq.1 i j),
        show V (i + (Nx : ℤ)) j = V i j from funext (hV.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedDensity]
      rw [show q i (j + (Ny : ℤ)) = q i j from funext (hq.2 i j),
        show V i (j + (Ny : ℤ)) = V i j from funext (hV.2 i j)]⟩
  have hpHF : ∀ {F S : ℤ → ℤ → Fin Nz → ℝ}, IsHorizPeriodicCol Nx Ny F →
      IsHorizPeriodicCol Nx Ny S → IsHorizPeriodic3D Nx Ny (cpEmbedHorizFlux F S) :=
    fun {F S} hF hS ↦
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedHorizFlux]
      rw [show F (i + (Nx : ℤ)) j = F i j from funext (hF.1 i j),
        show S (i + (Nx : ℤ)) j = S i j from funext (hS.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedHorizFlux]
      rw [show F i (j + (Ny : ℤ)) = F i j from funext (hF.2 i j),
        show S i (j + (Ny : ℤ)) = S i j from funext (hS.2 i j)]⟩
  have hpHA : ∀ {S : ℤ → ℤ → Fin Nz → ℝ}, IsHorizPeriodicCol Nx Ny S →
      IsHorizPeriodic3D Nx Ny (cpEmbedHorizArea S) := fun {S} hS ↦
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedHorizArea]
      rw [show S (i + (Nx : ℤ)) j = S i j from funext (hS.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedHorizArea]
      rw [show S i (j + (Ny : ℤ)) = S i j from funext (hS.2 i j)]⟩
  have hpVA : IsHorizPeriodic3D Nx Ny (cpEmbedVertArea Sz) :=
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedVertArea]
      rw [show Sz (i + (Nx : ℤ)) j = Sz i j from funext (hSz.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedVertArea]
      rw [show Sz i (j + (Ny : ℤ)) = Sz i j from funext (hSz.2 i j)]⟩
  have hpVF1 : IsHorizPeriodic3D Nx Ny (cpEmbedVertFlux Fz1 Sz) :=
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedVertFlux, cpEmbedVertArea]
      rw [show Fz1 (i + (Nx : ℤ)) j = Fz1 i j from funext (hFz1.1 i j),
        show Sz (i + (Nx : ℤ)) j = Sz i j from funext (hSz.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedVertFlux, cpEmbedVertArea]
      rw [show Fz1 i (j + (Ny : ℤ)) = Fz1 i j from funext (hFz1.2 i j),
        show Sz i (j + (Ny : ℤ)) = Sz i j from funext (hSz.2 i j)]⟩
  have hpV : IsHorizPeriodic3D Nx Ny (cpEmbedVol V) :=
    ⟨fun i j r ↦ by
      dsimp only [cpEmbedVol]
      rw [show V (i + (Nx : ℤ)) j = V i j from funext (hV.1 i j)],
     fun i j r ↦ by
      dsimp only [cpEmbedVol]
      rw [show V i (j + (Ny : ℤ)) = V i j from funext (hV.2 i j)]⟩
  have hpM : IsHorizPeriodic3D Nx Ny (cpEmbedTracer m) :=
    ⟨fun i j r ↦ by dsimp only [cpEmbedTracer]; rw [hm.1],
     fun i j r ↦ by dsimp only [cpEmbedTracer]; rw [hm.2]⟩
  have hcons := swift3DFluxTracerMassStep_conservation_horizPeriodic hsh
    (Fz2 := cpEmbedVertFlux Fz2 Sz) (dt := dt) hNx hNy
    (a := (0 : ℤ)) (b := (Nz : ℤ)) (Nat.cast_nonneg Nz)
    (hpD hρ) (hpD hρZ) (hpD hρX) (hpD hρY) hpM (hpHF hFx hSx) (hpHF hFy hSy)
    hpVF1 (hpHA hSx) (hpHA hSy) hpVA hpV
    (fun i _ j _ ↦ hρV.lineZ i j) (fun i _ j _ ↦ hρXYV.lineZ i j)
    (fun i _ j _ ↦ by dsimp only [cpEmbedVertFlux]; rw [dite_eq_right (by omega)])
    (fun i _ j _ ↦ by dsimp only [cpEmbedVertFlux]; rw [dite_eq_right (by omega)])
    (fun i _ j _ ↦ by dsimp only [cpEmbedVertFlux]; rw [dite_eq_right (by omega)])
    (fun i _ j _ ↦ by dsimp only [cpEmbedVertFlux]; rw [dite_eq_right (by omega)])
    (fun i _ j _ r hr ↦ by
      rw [mem_Icc] at hr; dsimp only [cpEmbedVol]; rw [dite_eq_left hr]
      exact (cpShiftedVol_pos hNz (hV_pos i j) ⟨r.toNat, by omega⟩).ne')
  have hbij : ∀ (g : ℤ → ℝ),
      (∑ k : Fin (Nz + 1), g (k.val : ℤ)) = ∑ r ∈ Icc (0 : ℤ) (Nz : ℤ), g r := fun g ↦
    Finset.sum_bij (fun (k : Fin (Nz + 1)) _ ↦ (k.val : ℤ))
      (fun k _ ↦ mem_Icc.2 ⟨Nat.cast_nonneg _, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Int.ofNat.inj h))
      (fun r hr ↦ ⟨⟨r.toNat, by rw [mem_Icc] at hr; omega⟩, mem_univ _,
        by rw [mem_Icc] at hr; exact Int.toNat_of_nonneg hr.1⟩)
      (fun _ _ ↦ rfl)
  have hlhs : ∀ i j,
      (∑ k : Fin (Nz + 1), cpShiftedVol (V i j) k *
        cpSwift3DTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k) =
      ∑ r ∈ Icc (0 : ℤ) (Nz : ℤ), cpEmbedVol V i j r *
        swift3DFluxTracerMassStep subgrid
          (cpEmbedDensity ρ V) (cpEmbedDensity ρZ V) (cpEmbedDensity ρX V)
          (cpEmbedDensity ρY V) (cpEmbedDensity ρXY V) (cpEmbedTracer m)
          (cpEmbedHorizFlux Fx Sx) (cpEmbedHorizFlux Fy Sy)
          (cpEmbedVertFlux Fz1 Sz) (cpEmbedVertFlux Fz2 Sz)
          (cpEmbedHorizArea Sx) (cpEmbedHorizArea Sy) (cpEmbedVertArea Sz)
          dt (cpEmbedVol V) i j r := fun i j ↦ by
    rw [← hbij]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ (Nz : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
    dsimp only [cpEmbedVol, cpSwift3DTracerMassStep]
    rw [dite_eq_left hk]; simp only [Int.toNat_natCast, Fin.eta]
  have hrhs : ∀ i j,
      (∑ k : Fin (Nz + 1), cpShiftedVol (V i j) k *
        (cpRemapDensity (ρ i j) (V i j) k * m i j k)) =
      ∑ r ∈ Icc (0 : ℤ) (Nz : ℤ), cpEmbedVol V i j r *
        (cpEmbedDensity ρ V i j r * cpEmbedTracer m i j r) := fun i j ↦ by
    rw [← hbij]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ (Nz : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
    have hkl : ¬ ((k.val : ℤ) < 0) := by omega
    dsimp only [cpEmbedVol, cpEmbedDensity, cpEmbedTracer]
    rw [dite_eq_left hk, dite_eq_left hk]; simp only [hkl, ite_false, hk.2, ite_true,
      Int.toNat_natCast, Fin.eta]
  simp_rw [hlhs, hrhs]; exact hcons

private lemma cpEmbedVol_pos {Nz : ℕ} (hNz : 0 < Nz) {V : ℤ → ℤ → Fin Nz → ℝ}
    (hV : ∀ p q l, 0 < V p q l) (p q r : ℤ) : 0 < cpEmbedVol V p q r := by
  dsimp only [cpEmbedVol]
  split_ifs with hr
  · exact cpShiftedVol_pos hNz (hV p q) _
  · exact one_pos

private lemma cpEmbedHorizArea_pos {Nz : ℕ} (hNz : 0 < Nz) {S : ℤ → ℤ → Fin Nz → ℝ}
    (hS : ∀ p q l, 0 < S p q l) (p q r : ℤ) : 0 < cpEmbedHorizArea S p q r := by
  dsimp only [cpEmbedHorizArea]
  split_ifs with hr
  · exact cpHalfSplit_pos hNz (hS p q) _
  · exact one_pos

private lemma cpEmbedVertArea_pos {Nz : ℕ} {Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ}
    (hSz : ∀ p q f, 0 < Sz p q f) (p q r : ℤ) : 0 < cpEmbedVertArea Sz p q r := by
  dsimp only [cpEmbedVertArea]
  split_ifs with hr
  · linarith [hSz p q ⟨r.toNat, by omega⟩, hSz p q ⟨r.toNat + 1, by omega⟩]
  · exact one_pos

private lemma cpEmbedDensity_at_fin {Nz : ℕ} (ρ V : ℤ → ℤ → Fin Nz → ℝ)
    (i j : ℤ) (k : Fin (Nz + 1)) :
    cpEmbedDensity ρ V i j (k.val : ℤ) = cpRemapDensity (ρ i j) (V i j) k := by
  have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) ≤ (Nz : ℤ) := ⟨Nat.cast_nonneg _, by omega⟩
  dsimp only [cpEmbedDensity]; rw [dite_eq_left hk]; simp only [Int.toNat_natCast, Fin.eta]

private lemma cpEmbed_stage_masses_pos {Nx Ny Nz : ℕ}
    {ρ ρZ ρX ρY ρXY V : ℤ → ℤ → Fin Nz → ℝ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hρZ_per : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX_per : IsHorizPeriodicCol Nx Ny ρX) (hρY_per : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY_per : IsHorizPeriodicCol Nx Ny ρXY)
    (hV : ∀ p q l, 0 < V p q l)
    (hρ_pos : ∀ p q l, 0 < ρ p q l) (hρZ_pos : ∀ p q l, 0 < ρZ p q l)
    (hρX_pos : ∀ p q l, 0 < ρX p q l) (hρY_pos : ∀ p q l, 0 < ρY p q l)
    (hρXY_pos : ∀ p q l, 0 < ρXY p q l) :
    IsUniformlyPositive3D (fun p q r ↦ cpEmbedDensity ρ V p q r * cpEmbedVol V p q r) ∧
      IsUniformlyPositive3D (fun p q r ↦ cpEmbedDensity ρZ V p q r * cpEmbedVol V p q r) ∧
      IsUniformlyPositive3D (fun p q r ↦ cpEmbedDensity ρX V p q r * cpEmbedVol V p q r) ∧
      IsUniformlyPositive3D (fun p q r ↦ cpEmbedDensity ρY V p q r * cpEmbedVol V p q r) ∧
      IsUniformlyPositive3D (fun p q r ↦ cpEmbedDensity ρXY V p q r * cpEmbedVol V p q r) :=
  ⟨isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρ_per hV_per hρ_pos hV,
   isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρZ_per hV_per hρZ_pos hV,
   isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρX_per hV_per hρX_pos hV,
   isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρY_per hV_per hρY_pos hV,
   isUniformlyPositive3D_cpEmbedMass hNx hNy hNz hρXY_per hV_per hρXY_pos hV⟩

/-- Charney–Phillips staggered 3D SWIFT consistency (constant preservation): when `m \equiv K` and
primary stage densities satisfy the 5 primary continuity equations with rigid-lid vertical
boundaries, the staggered tracer update preserves `K` identically. -/
theorem cpSwift3DTracerMixStep_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {Nx Ny Nz : ℕ}
    {ρ ρZ ρX ρY ρXY ρNext Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ} {dt : ℝ}
    (i j : ℤ) (k : Fin (Nz + 1))
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz) (hdt : 0 < dt)
    (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hρZ_per : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX_per : IsHorizPeriodicCol Nx Ny ρX) (hρY_per : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY_per : IsHorizPeriodicCol Nx Ny ρXY)
    (hV : ∀ p q l, 0 < V p q l) (hSx : ∀ p q l, 0 < Sx p q l)
    (hSy : ∀ p q l, 0 < Sy p q l) (hSz : ∀ p q f, 0 < Sz p q f)
    (hρ_pos : ∀ p q l, 0 < ρ p q l) (hρZ_pos : ∀ p q l, 0 < ρZ p q l)
    (hρX_pos : ∀ p q l, 0 < ρX p q l) (hρY_pos : ∀ p q l, 0 < ρY p q l)
    (hρXY_pos : ∀ p q l, 0 < ρXY p q l) (hρNext_pos : ∀ l, 0 < ρNext i j l)
    (hFz1_0 : ∀ p q, Fz1 p q ⟨0, by omega⟩ = 0) (hFz1_N : ∀ p q, Fz1 p q ⟨Nz, by omega⟩ = 0)
    (hFz2_0 : ∀ p q, Fz2 p q ⟨0, by omega⟩ = 0) (hFz2_N : ∀ p q, Fz2 p q ⟨Nz, by omega⟩ = 0)
    (hPrimZ : ∀ p q (l : Fin Nz), ρZ p q l = ρ p q l - dt *
      (Fz1 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz1 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hPrimX : ∀ p q (l : Fin Nz), ρX p q l = ρZ p q l - dt *
      (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l)
    (hPrimY : ∀ p q (l : Fin Nz), ρY p q l = ρZ p q l - dt *
      (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimXY : ∀ p q (l : Fin Nz), ρXY p q l = ρZ p q l -
      dt * (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l -
      dt * (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimNext : ∀ p q (l : Fin Nz), ρNext p q l = ρXY p q l - dt *
      (Fz2 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz2 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l) :
    cpSwift3DTracerMassStep subgrid ρ ρZ ρX ρY ρXY (fun _ _ _ ↦ K) Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k = K * cpRemapDensity (ρNext i j) (V i j) k ∧
      cpSwift3DTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext (fun _ _ _ ↦ K) Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k = K := by
  obtain ⟨hEqZ, hEqX, hEqY, hEqXY, hEqNext⟩ := cpEmbed_continuity_eqs hNz hV hSx hSy hSz
    hFz1_0 hFz1_N hFz2_0 hFz2_N hPrimZ hPrimX hPrimY hPrimXY hPrimNext
  obtain ⟨hM, hMZ, hMX, hMY, hMXY⟩ := cpEmbed_stage_masses_pos hNx hNy hNz hV_per
    hρ_per hρZ_per hρX_per hρY_per hρXY_per hV hρ_pos hρZ_pos hρX_pos hρY_pos hρXY_pos
  have hNext_k := cpEmbedDensity_at_fin ρNext V i j k
  have hres := swift3DFluxTracerMixStep_const hconst K i j (k.val : ℤ)
    (cpEmbedHorizArea_pos hNz hSx) (cpEmbedHorizArea_pos hNz hSy) (cpEmbedVertArea_pos hSz) hdt
    hM hMZ hMX hMY hMXY
    (by rw [hNext_k]; exact (cpRemapDensity_pos hNz hρNext_pos (hV i j) k).ne')
    hEqZ hEqX hEqY hEqXY (hEqNext i j (k.val : ℤ))
  have hmK : cpEmbedTracer (fun _ _ (_ : Fin (Nz + 1)) ↦ K) = fun _ _ _ ↦ K := rfl
  dsimp only [cpSwift3DTracerMassStep, cpSwift3DTracerMixStep]
  rw [hmK, hres.2.2.2.2.1, hres.2.2.2.2.2, hNext_k]; exact ⟨rfl, rfl⟩

/-- Charney–Phillips staggered 3D SWIFT arbitrary-Courant monotonicity for any
cell-average-preserving, range-bounded subgrid scheme on a horizontally-periodic mesh. -/
theorem cpSwift3DTracerMixStep_mem_Icc {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {Nx Ny Nz : ℕ} {ρ ρZ ρX ρY ρXY ρNext Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {m : ℤ → ℤ → Fin (Nz + 1) → ℝ} {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ}
    {dt mMin mMax : ℝ} {i j : ℤ} {k : Fin (Nz + 1)}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz) (hdt : 0 < dt)
    (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hρZ_per : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX_per : IsHorizPeriodicCol Nx Ny ρX) (hρY_per : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY_per : IsHorizPeriodicCol Nx Ny ρXY)
    (hV : ∀ p q l, 0 < V p q l) (hSx : ∀ p q l, 0 < Sx p q l)
    (hSy : ∀ p q l, 0 < Sy p q l) (hSz : ∀ p q f, 0 < Sz p q f)
    (hρ_pos : ∀ p q l, 0 < ρ p q l) (hρZ_pos : ∀ p q l, 0 < ρZ p q l)
    (hρX_pos : ∀ p q l, 0 < ρX p q l) (hρY_pos : ∀ p q l, 0 < ρY p q l)
    (hρXY_pos : ∀ p q l, 0 < ρXY p q l) (hρNext_pos : ∀ l, 0 < ρNext i j l)
    (hFz1_0 : ∀ p q, Fz1 p q ⟨0, by omega⟩ = 0) (hFz1_N : ∀ p q, Fz1 p q ⟨Nz, by omega⟩ = 0)
    (hFz2_0 : ∀ p q, Fz2 p q ⟨0, by omega⟩ = 0) (hFz2_N : ∀ p q, Fz2 p q ⟨Nz, by omega⟩ = 0)
    (hPrimZ : ∀ p q (l : Fin Nz), ρZ p q l = ρ p q l - dt *
      (Fz1 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz1 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hPrimX : ∀ p q (l : Fin Nz), ρX p q l = ρZ p q l - dt *
      (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l)
    (hPrimY : ∀ p q (l : Fin Nz), ρY p q l = ρZ p q l - dt *
      (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimXY : ∀ p q (l : Fin Nz), ρXY p q l = ρZ p q l -
      dt * (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l -
      dt * (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimNext : ∀ p q (l : Fin Nz), ρNext p q l = ρXY p q l - dt *
      (Fz2 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz2 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hm : ∀ p q k', mMin ≤ m p q k' ∧ m p q k' ≤ mMax) :
    mMin ≤ cpSwift3DTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k ∧
      cpSwift3DTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k ≤ mMax := by
  obtain ⟨hEqZ, hEqX, hEqY, hEqXY, hEqNext⟩ := cpEmbed_continuity_eqs hNz hV hSx hSy hSz
    hFz1_0 hFz1_N hFz2_0 hFz2_N hPrimZ hPrimX hPrimY hPrimXY hPrimNext
  obtain ⟨hM, hMZ, hMX, hMY, hMXY⟩ := cpEmbed_stage_masses_pos hNx hNy hNz hV_per
    hρ_per hρZ_per hρX_per hρY_per hρXY_per hV hρ_pos hρZ_pos hρX_pos hρY_pos hρXY_pos
  exact swift3DFluxTracerMixStep_mem_Icc havg hrange
    (cpEmbedVol_pos hNz hV) (cpEmbedHorizArea_pos hNz hSx) (cpEmbedHorizArea_pos hNz hSy)
    (cpEmbedVertArea_pos hSz) hdt hM hMZ hMX hMY hMXY
    (by rw [cpEmbedDensity_at_fin]; exact cpRemapDensity_pos hNz hρNext_pos (hV i j) k)
    hEqZ hEqX hEqY hEqXY (hEqNext i j (k.val : ℤ))
    (fun p q r ↦ hm p q _)

/-- Charney–Phillips staggered 3D SWIFT arbitrary-Courant monotonicity specialized to
`ppmLimitedSubgrid`. -/
theorem cpSwift3DTracerMixStep_ppmLimited_mem_Icc
    {Nx Ny Nz : ℕ} {ρ ρZ ρX ρY ρXY ρNext Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {m : ℤ → ℤ → Fin (Nz + 1) → ℝ} {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ}
    {dt mMin mMax : ℝ} {i j : ℤ} {k : Fin (Nz + 1)}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz) (hdt : 0 < dt)
    (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hρZ_per : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX_per : IsHorizPeriodicCol Nx Ny ρX) (hρY_per : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY_per : IsHorizPeriodicCol Nx Ny ρXY)
    (hV : ∀ p q l, 0 < V p q l) (hSx : ∀ p q l, 0 < Sx p q l)
    (hSy : ∀ p q l, 0 < Sy p q l) (hSz : ∀ p q f, 0 < Sz p q f)
    (hρ_pos : ∀ p q l, 0 < ρ p q l) (hρZ_pos : ∀ p q l, 0 < ρZ p q l)
    (hρX_pos : ∀ p q l, 0 < ρX p q l) (hρY_pos : ∀ p q l, 0 < ρY p q l)
    (hρXY_pos : ∀ p q l, 0 < ρXY p q l) (hρNext_pos : ∀ l, 0 < ρNext i j l)
    (hFz1_0 : ∀ p q, Fz1 p q ⟨0, by omega⟩ = 0) (hFz1_N : ∀ p q, Fz1 p q ⟨Nz, by omega⟩ = 0)
    (hFz2_0 : ∀ p q, Fz2 p q ⟨0, by omega⟩ = 0) (hFz2_N : ∀ p q, Fz2 p q ⟨Nz, by omega⟩ = 0)
    (hPrimZ : ∀ p q (l : Fin Nz), ρZ p q l = ρ p q l - dt *
      (Fz1 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz1 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hPrimX : ∀ p q (l : Fin Nz), ρX p q l = ρZ p q l - dt *
      (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l)
    (hPrimY : ∀ p q (l : Fin Nz), ρY p q l = ρZ p q l - dt *
      (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimXY : ∀ p q (l : Fin Nz), ρXY p q l = ρZ p q l -
      dt * (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l -
      dt * (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimNext : ∀ p q (l : Fin Nz), ρNext p q l = ρXY p q l - dt *
      (Fz2 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz2 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hm : ∀ p q k', mMin ≤ m p q k' ∧ m p q k' ≤ mMax) :
    mMin ≤ cpSwift3DTracerMixStep ppmLimitedSubgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k ∧
      cpSwift3DTracerMixStep ppmLimitedSubgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k ≤ mMax :=
  cpSwift3DTracerMixStep_mem_Icc isCellAvgSubgrid_ppmLimited isRangeBoundedSubgrid_ppmLimited
    hNx hNy hNz hdt hV_per hρ_per hρZ_per hρX_per hρY_per hρXY_per hV hSx hSy hSz
    hρ_pos hρZ_pos hρX_pos hρY_pos hρXY_pos hρNext_pos hFz1_0 hFz1_N hFz2_0 hFz2_N
    hPrimZ hPrimX hPrimY hPrimXY hPrimNext hm

/-- Charney–Phillips staggered 3D SWIFT arbitrary-Courant positivity preservation for
`ppmLimitedSubgrid` without requiring a global upper bound on `m`. -/
theorem cpSwift3DTracerMixStep_ppmLimited_nonneg
    {Nx Ny Nz : ℕ} {ρ ρZ ρX ρY ρXY ρNext Fx Fy Sx Sy V : ℤ → ℤ → Fin Nz → ℝ}
    {m : ℤ → ℤ → Fin (Nz + 1) → ℝ} {Fz1 Fz2 Sz : ℤ → ℤ → Fin (Nz + 1) → ℝ}
    {dt : ℝ} {i j : ℤ} {k : Fin (Nz + 1)}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz) (hdt : 0 < dt)
    (hV_per : IsHorizPeriodicCol Nx Ny V)
    (hρ_per : IsHorizPeriodicCol Nx Ny ρ) (hρZ_per : IsHorizPeriodicCol Nx Ny ρZ)
    (hρX_per : IsHorizPeriodicCol Nx Ny ρX) (hρY_per : IsHorizPeriodicCol Nx Ny ρY)
    (hρXY_per : IsHorizPeriodicCol Nx Ny ρXY)
    (hV : ∀ p q l, 0 < V p q l) (hSx : ∀ p q l, 0 < Sx p q l)
    (hSy : ∀ p q l, 0 < Sy p q l) (hSz : ∀ p q f, 0 < Sz p q f)
    (hρ_pos : ∀ p q l, 0 < ρ p q l) (hρZ_pos : ∀ p q l, 0 < ρZ p q l)
    (hρX_pos : ∀ p q l, 0 < ρX p q l) (hρY_pos : ∀ p q l, 0 < ρY p q l)
    (hρXY_pos : ∀ p q l, 0 < ρXY p q l) (hρNext_pos : ∀ l, 0 < ρNext i j l)
    (hFz1_0 : ∀ p q, Fz1 p q ⟨0, by omega⟩ = 0) (hFz1_N : ∀ p q, Fz1 p q ⟨Nz, by omega⟩ = 0)
    (hFz2_0 : ∀ p q, Fz2 p q ⟨0, by omega⟩ = 0) (hFz2_N : ∀ p q, Fz2 p q ⟨Nz, by omega⟩ = 0)
    (hPrimZ : ∀ p q (l : Fin Nz), ρZ p q l = ρ p q l - dt *
      (Fz1 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz1 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hPrimX : ∀ p q (l : Fin Nz), ρX p q l = ρZ p q l - dt *
      (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l)
    (hPrimY : ∀ p q (l : Fin Nz), ρY p q l = ρZ p q l - dt *
      (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimXY : ∀ p q (l : Fin Nz), ρXY p q l = ρZ p q l -
      dt * (Fx p q l * Sx p q l - Fx (p - 1) q l * Sx (p - 1) q l) / V p q l -
      dt * (Fy p q l * Sy p q l - Fy p (q - 1) l * Sy p (q - 1) l) / V p q l)
    (hPrimNext : ∀ p q (l : Fin Nz), ρNext p q l = ρXY p q l - dt *
      (Fz2 p q ⟨l.val + 1, by omega⟩ * Sz p q ⟨l.val + 1, by omega⟩ -
        Fz2 p q ⟨l.val, by omega⟩ * Sz p q ⟨l.val, by omega⟩) / V p q l)
    (hm : ∀ p q k', 0 ≤ m p q k') :
    0 ≤ cpSwift3DTracerMixStep ppmLimitedSubgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
        Sx Sy Sz dt V i j k := by
  obtain ⟨hEqZ, hEqX, hEqY, hEqXY, hEqNext⟩ := cpEmbed_continuity_eqs hNz hV hSx hSy hSz
    hFz1_0 hFz1_N hFz2_0 hFz2_N hPrimZ hPrimX hPrimY hPrimXY hPrimNext
  obtain ⟨hM, hMZ, hMX, hMY, hMXY⟩ := cpEmbed_stage_masses_pos hNx hNy hNz hV_per
    hρ_per hρZ_per hρX_per hρY_per hρXY_per hV hρ_pos hρZ_pos hρX_pos hρY_pos hρXY_pos
  exact swift3DFluxTracerMixStep_ppmLimited_nonneg
    (cpEmbedVol_pos hNz hV) (cpEmbedHorizArea_pos hNz hSx) (cpEmbedHorizArea_pos hNz hSy)
    (cpEmbedVertArea_pos hSz) hdt hM hMZ hMX hMY hMXY
    (by rw [cpEmbedDensity_at_fin]; exact cpRemapDensity_pos hNz hρNext_pos (hV i j) k)
    hEqZ hEqX hEqY hEqXY (hEqNext i j (k.val : ℤ))
    (fun p q r ↦ hm p q _)

/-- Concrete large-Courant (`c = 2 > 1`) non-vacuity witness on a `2 × 2 × 2` Charney–Phillips
staggered mesh (`3` shifted vertical levels), confirming joint satisfiability of all hypotheses of
`cpSwift3DTracerMixStep_ppmLimited_mem_Icc`. -/
theorem cpSwift3D_largeCourant_c2_nonvacuity :
    let ρ : ℤ → ℤ → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let Fh : ℤ → ℤ → Fin 2 → ℝ := fun _ _ _ ↦ 2
    let Fz : ℤ → ℤ → Fin 3 → ℝ := fun _ _ _ ↦ 0
    let Sh : ℤ → ℤ → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let Sz : ℤ → ℤ → Fin 3 → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → Fin 2 → ℝ := fun _ _ _ ↦ 1
    let m : ℤ → ℤ → Fin 3 → ℝ := fun i _ k ↦ if (i + (k.val : ℤ)) % 2 = 0 then 1 else 0
    1 < NumericalAnalysis.courantNumber (Fh 0 0 0) 1 1 ∧
      m 0 0 ⟨0, by decide⟩ = 1 ∧ m 0 0 ⟨1, by decide⟩ = 0 ∧
      (∀ (i j : ℤ) (k : Fin 3),
        0 ≤ cpSwift3DTracerMixStep ppmLimitedSubgrid ρ ρ ρ ρ ρ ρ m Fh Fh Fz Fz Sh Sh Sz 1 V i j k ∧
          cpSwift3DTracerMixStep ppmLimitedSubgrid ρ ρ ρ ρ ρ ρ m Fh Fh Fz Fz Sh Sh Sz 1 V i j k ≤
            1) := by
  intro ρ Fh Fz Sh Sz V m
  have hPer : IsHorizPeriodicCol 2 2 ρ := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  refine ⟨by rw [NumericalAnalysis.courantNumber_apply]; norm_num [Fh], by norm_num [m],
    by norm_num [m],
    fun i j k ↦ cpSwift3DTracerMixStep_ppmLimited_mem_Icc (by decide) (by decide) (by decide)
      one_pos ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩ hPer hPer hPer hPer hPer
      (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos)
      (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos) (fun _ _ _ ↦ one_pos)
      (fun _ _ _ ↦ one_pos) (fun _ ↦ one_pos) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ _ ↦ by norm_num [ρ, Fz, Sz, V])
      (fun _ _ _ ↦ by norm_num [ρ, Fh, Sh, V]) (fun _ _ _ ↦ by norm_num [ρ, Fh, Sh, V])
      (fun _ _ _ ↦ by norm_num [ρ, Fh, Sh, V]) (fun _ _ _ ↦ by norm_num [ρ, Fz, Sz, V])
      (fun p q k' ↦ by dsimp only [m]; split_ifs <;> norm_num)⟩

end CharneyPhillips

end Papers.arxiv_2405_20006
