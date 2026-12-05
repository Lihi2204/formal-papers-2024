module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Delta

import Mathlib.Tactic.FinCases

/-!
# Helpers for Cases `1Δ'` and `1Δ'_2`

Geometry, doctor-map, unsafety, special-configuration disjointness, and step-assembly helpers
supporting Cases `1Δ'` ($\Delta'$) and `1Δ'_2` ($\Delta'_2$) of Alice's winning $4$-coloring
strategy on $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Figure 3). All proofs use standard
Lean axioms.

## Main declarations

- `dp_full`, `dp2_full`: unpacked witness forms for valid $\Delta'$ and $\Delta'_2$ configurations.
- `dp_finish_step`, `dp_finish_clean`: step-assembly helpers preserving all other active special
  configurations.

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Cases `1Δ'` and `1Δ'_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

section Case1DeltaPrimeHelpers

variable {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
  {specials : List SpecialConfig}

/-- Two-move grid coloring update: Bob colors `vB` with `aB`, then Alice colors `vA` with `aA`. -/
abbrev upd2 (c : Fin 4 × Fin n → Option (Fin 4))
    (vB vA : Fin 4 × Fin n) (aB aA : Fin 4) : Fin 4 × Fin n → Option (Fin 4) :=
  Function.update (Function.update c vB (some aB)) vA (some aA)

/-! ### 1. Compact Grid, Flip, Doctor, and Coordinate Helpers -/

lemma fin_eq_of_int_eq {a b : Fin n} (h : (a : ℤ) = (b : ℤ)) : a = b := Fin.ext (by omega)

private lemma snd_int_eq {r₁ r₂ : Fin 4} {j₁ j₂ : Fin n} (h : (r₁, j₁) = (r₂, j₂)) :
    (j₁ : ℤ) = (j₂ : ℤ) := congrArg (fun x : Fin n ↦ (x : ℤ)) (Prod.mk.inj h).2

lemma pair_eq_of_int {w : Fin 4 × Fin n} {r : Fin 4} {j : Fin n}
    (hr : w.1 = r) (hj : (w.2 : ℤ) = (j : ℤ)) : w = (r, j) := Prod.ext hr (fin_eq_of_int_eq hj)

lemma flipRow_pair_ne {hf : Bool} {i k : Fin 4} (hik : i ≠ k) {j₁ j₂ : Fin n} :
    (flipRow hf i, j₁) ≠ (flipRow hf k, j₂) := fun h ↦ hik ((flipRow_inj hf).mp (Prod.mk.inj h).1)

lemma col_pair_ne {r₁ r₂ : Fin 4} {j₁ j₂ : Fin n} (hj : (j₁ : ℤ) ≠ (j₂ : ℤ)) :
    (r₁, j₁) ≠ (r₂, j₂) := fun h ↦ hj (snd_int_eq h)

lemma upd_eq_none_of_colAt {vB : Fin 4 × Fin n} {aB r : Fin 4} {j : Fin n} {k : ℤ}
    (h : colAt c r k = none) (hj : (j : ℤ) = k) (hne : (r, j) ≠ vB) :
    Function.update c vB (some aB) (r, j) = none := by
  rw [Function.update_of_ne hne, ← colAt_fin c, hj]; exact h

lemma pair_flipRow_cases (hf : Bool) (w : Fin 4 × Fin n) {j : Fin n}
    (hj : (w.2 : ℤ) = (j : ℤ)) :
    w = (flipRow hf 0, j) ∨ w = (flipRow hf 1, j) ∨
    w = (flipRow hf 2, j) ∨ w = (flipRow hf 3, j) := by
  have h1 : w = (flipRow hf (flipRow hf w.1), j) :=
    Prod.ext (flipRow_flipRow hf w.1).symm (fin_eq_of_int_eq hj)
  rcases fin4_eq_cases (flipRow hf w.1) with hr | hr | hr | hr <;> rw [hr] at h1
  exacts [Or.inl h1, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h1)), Or.inr (Or.inr (Or.inr h1))]

private lemma flipRow_ne_of_ne {a b : Bool} (h : a ≠ b) :
    flipRow a 1 = flipRow b 2 ∧ flipRow a 0 = flipRow b 3 := by cases a <;> cases b <;> simp_all

private lemma flipRow_mid_mem (hf₁ hf₂ : Bool) (r : Fin 4) (hr : r = 1 ∨ r = 2) :
    flipRow hf₁ r = flipRow hf₂ 1 ∨ flipRow hf₁ r = flipRow hf₂ 2 := by
  cases hf₁ <;> cases hf₂ <;> rcases hr with rfl | rfl <;> decide

private lemma flipRow_end_mem (hf₁ hf₂ : Bool) (r : Fin 4) (hr : r = 0 ∨ r = 3) :
    flipRow hf₁ r = flipRow hf₂ 0 ∨ flipRow hf₁ r = flipRow hf₂ 3 := by
  cases hf₁ <;> cases hf₂ <;> rcases hr with rfl | rfl <;> decide

private lemma colAt_mid_contra {hf₁ hf₂ : Bool} {k : ℤ} {a r : Fin 4} (hr : r = 1 ∨ r = 2)
    (hs : colAt c (flipRow hf₁ r) k = some a)
    (h1 : colAt c (flipRow hf₂ 1) k = none) (h2 : colAt c (flipRow hf₂ 2) k = none) : False := by
  rcases flipRow_mid_mem hf₁ hf₂ r hr with h | h <;> rw [h] at hs <;> simp_all

private lemma colAt_end_contra {hf₁ hf₂ : Bool} {k : ℤ} {a r : Fin 4} (hr : r = 0 ∨ r = 3)
    (hs : colAt c (flipRow hf₁ r) k = some a)
    (h0 : colAt c (flipRow hf₂ 0) k = none) (h3 : colAt c (flipRow hf₂ 3) k = none) : False := by
  rcases flipRow_end_mem hf₁ hf₂ r hr with h | h <;> rw [h] at hs <;> simp_all

private lemma colAt_ends_contra {hf₁ hf₂ : Bool} {k : ℤ} {a r : Fin 4} (hr : r = 0 ∨ r = 3)
    (h0 : colAt c (flipRow hf₁ 0) k = some a) (h3 : colAt c (flipRow hf₁ 3) k = some a)
    (hn : colAt c (flipRow hf₂ r) k = none) : False := by
  rcases flipRow_end_mem hf₂ hf₁ r hr with h | h <;> rw [h] at hn <;> simp_all

private lemma adj_flipRow_0_eq {hf : Bool} {u : Fin 4} (h : (pathGraph 4).Adj (flipRow hf 0) u) :
    u = flipRow hf 1 := by cases hf <;> fin_cases u <;> simp [pathGraph_adj] at h ⊢

private lemma adj_flipRow_1_eq {hf : Bool} {u : Fin 4}
    (h : (pathGraph 4).Adj (flipRow hf 1) u) : u = flipRow hf 0 ∨ u = flipRow hf 2 := by
  cases hf <;> fin_cases u <;> simp [pathGraph_adj] at h ⊢

private lemma adj_flipRow_2_eq {hf : Bool} {u : Fin 4}
    (h : (pathGraph 4).Adj (flipRow hf 2) u) : u = flipRow hf 1 ∨ u = flipRow hf 3 := by
  cases hf <;> fin_cases u <;> simp [pathGraph_adj] at h ⊢

private lemma adj_flipRow_3_eq {hf : Bool} {u : Fin 4} (h : (pathGraph 4).Adj (flipRow hf 3) u) :
    u = flipRow hf 2 := by cases hf <;> fin_cases u <;> simp [pathGraph_adj] at h ⊢

private lemma adj_dir_fin_cases {dir : Bool} {k : ℤ} {jPrev j0 j1 ju : Fin n}
    (hp : (jPrev : ℤ) = k - stepDir dir) (h0 : (j0 : ℤ) = k)
    (h1 : (j1 : ℤ) = k + stepDir dir) (hadj : (pathGraph n).Adj j0 ju) :
    ju = jPrev ∨ ju = j1 := by
  rcases pathGraph_adj.mp hadj with ha | ha <;> rcases stepDir_eq_cases dir with d1 | d1 <;>
    first | exact Or.inl (fin_eq_of_int_eq (by omega)) | exact Or.inr (fin_eq_of_int_eq (by omega))

lemma adj_r1_cases {hf dir : Bool} {k : ℤ} {jPrev j0 j1 : Fin n}
    (hp : (jPrev : ℤ) = k - stepDir dir) (h0 : (j0 : ℤ) = k)
    (h1 : (j1 : ℤ) = k + stepDir dir) {u : Fin 4 × Fin n}
    (hadj : (pathGraph 4 □ pathGraph n).Adj (flipRow hf 1, j0) u) :
    u = (flipRow hf 0, j0) ∨ u = (flipRow hf 2, j0) ∨
    u = (flipRow hf 1, jPrev) ∨ u = (flipRow hf 1, j1) := by
  rcases u with ⟨ru, ju⟩; rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
  · dsimp only at hr hc; rw [← hc]
    exact (adj_flipRow_1_eq hr).imp (by rintro rfl; rfl) (fun h' ↦ Or.inl (by rw [h']))
  · dsimp only at hj_a hr; rw [← hr]
    exact Or.inr (Or.inr ((adj_dir_fin_cases hp h0 h1 hj_a).imp (by rintro rfl; rfl)
      (by rintro rfl; rfl)))

lemma upd2_eq_aB {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} (hne : vB ≠ vA) :
    upd2 c vB vA aB aA vB = some aB := by
  dsimp [upd2]; rw [Function.update_of_ne hne, Function.update_self]

lemma upd2_self_vA {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} :
    upd2 c vB vA aB aA vA = some aA := Function.update_self _ _ _

lemma upd2_of_ne_vA {vB vA w : Fin 4 × Fin n} {aB aA : Fin 4} (hne : w ≠ vA) :
    upd2 c vB vA aB aA w = Function.update c vB (some aB) w := Function.update_of_ne hne _ _

lemma isSafeVertex_upd2_vA {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} :
    IsSafeVertex (upd2 c vB vA aB aA) vA :=
  isSafeVertex_of_isSome (by rw [upd2_self_vA]; rfl)

lemma colAt_upd2_vB {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {r : Fin 4} {j : Fin n}
    {k : ℤ} (hk : (j : ℤ) = k) (hv : vB = (r, j)) (hne : vB ≠ vA) :
    colAt (upd2 c vB vA aB aA) r k = some aB := by
  rw [← hk, colAt_fin, ← hv]; exact upd2_eq_aB hne

lemma isSafeVertex_update_vB {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA) :
    IsSafeVertex (upd2 c vB vA aB aA) vB :=
  isSafeVertex_of_isSome (by rw [upd2_eq_aB (vA_ne_vB_of_moves hA).symm]; rfl)

lemma cleanDocs_update_none_of_ne (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    {p v : Fin 4 × Fin n} (hne : v ≠ p) :
    cleanDocs c (Function.update docs p none) v = cleanDocs c docs v :=
  Option.ext fun ⟨x₁, x₂⟩ ↦ by simp only [cleanDocs_eq_some_iff, Function.update_of_ne hne]

lemma not_safe_of_docs_or (hvd : ValidDoctorMap c docs) {p d₁ d₂ : Fin 4 × Fin n}
    (hd : docs p = some (d₁, d₂) ∨ docs p = some (d₂, d₁)) : ¬ IsSafeVertex c p :=
  hd.elim (fun hx ↦ (hvd.1 _ _ _ hx).1) (fun hx ↦ (hvd.1 _ _ _ hx).1)

lemma isDoctor_of_docs_or {p d₁ d₂ : Fin 4 × Fin n}
    (hd : docs p = some (d₁, d₂) ∨ docs p = some (d₂, d₁)) :
    IsDoctor docs d₁ ∧ IsDoctor docs d₂ :=
  ⟨hd.elim (⟨_, _, _, ·, Or.inl rfl⟩) (⟨_, _, _, ·, Or.inr rfl⟩),
   hd.elim (⟨_, _, _, ·, Or.inr rfl⟩) (⟨_, _, _, ·, Or.inl rfl⟩)⟩

private lemma validDocs_patient_eq_of_doc_pair (hvd : ValidDoctorMap c docs)
    {p q d₁ d₂ x₁ x₂ : Fin 4 × Fin n} (hp : docs p = some (d₁, d₂) ∨ docs p = some (d₂, d₁))
    (hq : docs q = some (x₁, x₂)) (hsh : x₁ = d₁ ∨ x₂ = d₁ ∨ x₁ = d₂ ∨ x₂ = d₂) : q = p := by
  rcases hp with hp' | hp' <;> rcases hsh with rfl | rfl | rfl | rfl <;>
    exact hvd.2 q p _ _ _ _ hq hp' (by simp)

lemma not_in_pair_of_not_doc {v q x₁ x₂ : Fin 4 × Fin n}
    (hnd : ¬ IsDoctor docs v) (hq : docs q = some (x₁, x₂)) : x₁ ≠ v ∧ x₂ ≠ v :=
  ⟨fun h' ↦ hnd ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩, fun h' ↦ hnd ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩⟩

lemma not_in_pair_of_safe_doc_pair (hvd : ValidDoctorMap c docs)
    {p d₁ d₂ q x₁ x₂ : Fin 4 × Fin n} (hp : docs p = some (d₁, d₂) ∨ docs p = some (d₂, d₁))
    (hsafe : IsSafeVertex c₂ p) (hq : docs q = some (x₁, x₂)) (hns : ¬ IsSafeVertex c₂ q) :
    (x₁ ≠ d₁ ∧ x₂ ≠ d₁) ∧ (x₁ ≠ d₂ ∧ x₂ ≠ d₂) := by
  have h := fun hsh ↦ hns (validDocs_patient_eq_of_doc_pair hvd hp hq hsh ▸ hsafe)
  exact ⟨⟨fun e ↦ h (Or.inl e), fun e ↦ h (Or.inr (Or.inl e))⟩,
    ⟨fun e ↦ h (Or.inr (Or.inr (Or.inl e))), fun e ↦ h (Or.inr (Or.inr (Or.inr e)))⟩⟩

lemma validDoctorMap_cleanDocs_two_moves {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hproper : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c) (hvd : ValidDoctorMap c docs)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hB_ok : ∀ q x₁ x₂, docs q = some (x₁, x₂) → ¬ IsSafeVertex (upd2 c vB vA aB aA) q →
      x₁ ≠ vB ∧ x₂ ≠ vB)
    (hA_ok : ∀ q x₁ x₂, docs q = some (x₁, x₂) → ¬ IsSafeVertex (upd2 c vB vA aB aA) q →
      x₁ ≠ vA ∧ x₂ ≠ vA) :
    ValidDoctorMap (upd2 c vB vA aB aA) (cleanDocs (upd2 c vB vA aB aA) docs) := by
  refine validDoctorMap_cleanDocs_of_extend
    ((hproper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
    (case1_ext_of_two_moves hB hA) hvd fun q x₁ x₂ hq hns ↦ ?_
  obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := hvd.1 q x₁ x₂ hq
  obtain ⟨h1B, h2B⟩ := hB_ok q x₁ x₂ hq hns; obtain ⟨h1A, h2A⟩ := hA_ok q x₁ x₂ hq hns
  dsimp [upd2]
  exact ⟨by rw [Function.update_of_ne h1A, Function.update_of_ne h1B]; exact hx₁,
    by rw [Function.update_of_ne h2A, Function.update_of_ne h2B]; exact hx₂⟩

private lemma not_border_of_dir_nonempty (hext : ∀ u x, c u = some x → c₂ u = some x)
    {dir : Bool} {k : Fin n} (hm : ¬ ColEmpty c ((k : ℤ) - stepDir dir))
    (hp : ¬ ColEmpty c ((k : ℤ) + stepDir dir)) :
    ¬ IsLeftBorder c₂ k ∧ ¬ IsRightBorder c₂ k := by
  refine ⟨fun hlb ↦ ?_, fun hrb ↦ ?_⟩ <;> rcases stepDir_eq_cases dir with d1 | d1 <;>
    [exact hm (colEmpty_of_ext_rev hext (by simpa [d1] using hlb.2.2));
     exact hp (colEmpty_of_ext_rev hext (by simpa [d1, sub_eq_add_neg] using hlb.2.2));
     exact hp (colEmpty_of_ext_rev hext (by simpa [d1] using hrb.2.2.1));
     exact hm (colEmpty_of_ext_rev hext (by simpa [d1, sub_neg_eq_add] using hrb.2.2.1))]

lemma not_colEmpty_adj_of_dir {dir : Bool} {k : Fin n} {r₁ r₂ x₁ x₂ : Fin 4}
    (hm : colAt c₂ r₁ ((k : ℤ) - stepDir dir) = some x₁)
    (hp : colAt c₂ r₂ ((k : ℤ) + stepDir dir) = some x₂)
    (hemp : ColEmpty c₂ ((k : ℤ) - 1) ∨ ColEmpty c₂ ((k : ℤ) + 1)) : False := by
  rcases hemp with he | he <;> rcases stepDir_eq_cases dir with d1 | d1 <;>
    [exact not_colEmpty_of_colAt_eq_some (by rwa [d1] at hm) he;
     exact not_colEmpty_of_colAt_eq_some (by rwa [d1, ← sub_eq_add_neg] at hp) he;
     exact not_colEmpty_of_colAt_eq_some (by rwa [d1] at hp) he;
     exact not_colEmpty_of_colAt_eq_some (by rwa [d1, sub_neg_eq_add] at hm) he]

private lemma hitsCase1_dp_cases {sp : SpecialConfig} (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    {w : Fin 4 × Fin n} (hhit : sp.HitsCase1 c w) :
    (w.1 = flipRow sp.hflip 1 ∧ (w.2 : ℤ) = (sp.col : ℤ) - stepDir sp.isRight) ∨
    (w.2 : ℤ) = (sp.col : ℤ) ∨ (w.2 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight ∨
    (sp.kind = .DP ∧ (w.2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight) :=
  hk.elim (fun h1 ↦ ((SpecialConfig.hitsCase1_DP_iff h1).mp hhit).imp id
    (·.imp id (·.imp id (⟨h1, ·⟩))))
    (fun h1 ↦ ((SpecialConfig.hitsCase1_DP2_iff h1).mp hhit).imp id (·.imp id Or.inl))

lemma sickCoord_eq_DP {sp : SpecialConfig} (hk : sp.kind = .DP) {r : Fin 4} {k j2 : Fin n}
    (hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight)
    (hsc : sp.sickCoord = (r, (k : ℤ))) : (r, k) = (flipRow sp.hflip 2, j2) := by
  rw [SpecialConfig.sickCoord_of_DP hk] at hsc
  rcases Prod.mk.inj hsc with ⟨h1, h2⟩; exact Prod.ext h1.symm (Fin.ext (by dsimp only; omega))

lemma sickCoord_eq_DP2 {sp : SpecialConfig} (hk : sp.kind = .DP2) {r : Fin 4} {k j1 : Fin n}
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight)
    (hsc : sp.sickCoord = (r, (k : ℤ))) : (r, k) = (flipRow sp.hflip 1, j1) := by
  rw [SpecialConfig.sickCoord_of_DP2 hk] at hsc
  rcases Prod.mk.inj hsc with ⟨h1, h2⟩; exact Prod.ext h1.symm (Fin.ext (by dsimp only; omega))

lemma dp_full {sp : SpecialConfig} (hk : sp.kind = .DP) (hv : sp.Valid c docs) :
    let r := flipRow sp.hflip; let j : ℤ := sp.col; let d := stepDir sp.isRight
    ∃ (jPrev j0 j1 j2 j3 : Fin n) (a : Fin 4),
      (jPrev : ℤ) = j - d ∧ (j0 : ℤ) = j ∧ (j1 : ℤ) = j + d ∧ (j2 : ℤ) = j + 2 * d ∧
      (j3 : ℤ) = j + 3 * d ∧ colAt c (r 2) (j - d) = some a ∧ colAt c (r 1) (j - d) = none ∧
      IsSafeVertex c (r 1, jPrev) ∧ colAt c (r 0) j = some a ∧ colAt c (r 3) j = some a ∧
      colAt c (r 1) j = none ∧ colAt c (r 2) j = none ∧ colAt c (r 0) (j + d) = none ∧
      colAt c (r 1) (j + d) = none ∧ colAt c (r 2) (j + d) = some a ∧
      colAt c (r 3) (j + d) = none ∧ colAt c (r 0) (j + 2 * d) = some a ∧
      colAt c (r 1) (j + 2 * d) = none ∧ colAt c (r 2) (j + 2 * d) = none ∧
      colAt c (r 3) (j + 2 * d) = none ∧ colAt c (r 1) (j + 3 * d) = some a ∧
      (docs (r 1, j0) = some ((r 1, jPrev), (r 2, j0)) ∨
        docs (r 1, j0) = some ((r 2, j0), (r 1, jPrev))) ∧
      (docs (r 1, j1) = some ((r 0, j1), (r 1, j2)) ∨
        docs (r 1, j1) = some ((r 1, j2), (r 0, j1))) := by
  obtain ⟨hb, a, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, h13,
    hd0, hd1⟩ := (SpecialConfig.valid_DP_iff hk).mp hv
  have hd := stepDir_eq_cases sp.isRight
  exact ⟨⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩,
    ⟨sp.col, by rcases hd with h' | h' <;> omega⟩,
    ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩,
    ⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩,
    ⟨((sp.col : ℤ) + 3 * stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩, a,
    Int.toNat_of_nonneg hb.1, rfl, Int.toNat_of_nonneg (by rcases hd with h' | h' <;> omega),
    Int.toNat_of_nonneg (by rcases hd with h' | h' <;> omega), Int.toNat_of_nonneg hb.2.2.1,
    hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, h13, hd0, hd1⟩

lemma dp2_full {sp : SpecialConfig} (hk : sp.kind = .DP2) (hv : sp.Valid c docs) :
    let r := flipRow sp.hflip; let j : ℤ := sp.col; let d := stepDir sp.isRight
    ∃ (jPrev j0 j1 j2 : Fin n) (a b : Fin 4), a ≠ b ∧
      (jPrev : ℤ) = j - d ∧ (j0 : ℤ) = j ∧ (j1 : ℤ) = j + d ∧ (j2 : ℤ) = j + 2 * d ∧
      colAt c (r 2) (j - d) = some a ∧ colAt c (r 1) (j - d) = none ∧
      IsSafeVertex c (r 1, jPrev) ∧ colAt c (r 0) j = some a ∧ colAt c (r 3) j = some a ∧
      colAt c (r 1) j = none ∧ colAt c (r 2) j = none ∧ colAt c (r 0) (j + d) = none ∧
      colAt c (r 1) (j + d) = none ∧ colAt c (r 2) (j + d) = some a ∧
      colAt c (r 3) (j + d) = none ∧ colAt c (r 0) (j + 2 * d) = some a ∧
      colAt c (r 1) (j + 2 * d) = some b ∧
      (docs (r 1, j0) = some ((r 1, jPrev), (r 2, j0)) ∨
        docs (r 1, j0) = some ((r 2, j0), (r 1, jPrev))) := by
  obtain ⟨hb, a, b, hab, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩ :=
    (SpecialConfig.valid_DP2_iff hk).mp hv
  have hd := stepDir_eq_cases sp.isRight
  exact ⟨⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩,
    ⟨sp.col, by rcases hd with h' | h' <;> omega⟩,
    ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩,
    ⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat, by rcases hd with h' | h' <;> omega⟩, a, b,
    hab, Int.toNat_of_nonneg hb.1, rfl, Int.toNat_of_nonneg (by rcases hd with h' | h' <;> omega),
    Int.toNat_of_nonneg hb.2.2.1,
    hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩

private lemma dp_core (h : ValidGridState c docs specials) {sp : SpecialConfig} (hm : sp ∈ specials)
    (hk : sp.kind = .DP ∨ sp.kind = .DP2) :
    let r := flipRow sp.hflip; let j : ℤ := sp.col; let d := stepDir sp.isRight
    ∃ (jPrev j0 j1 j2 : Fin n) (a : Fin 4),
      (jPrev : ℤ) = j - d ∧ (j0 : ℤ) = j ∧ (j1 : ℤ) = j + d ∧ (j2 : ℤ) = j + 2 * d ∧
      colAt c (r 2) (j - d) = some a ∧ colAt c (r 1) (j - d) = none ∧
      IsSafeVertex c (r 1, jPrev) ∧ colAt c (r 0) j = some a ∧ colAt c (r 3) j = some a ∧
      colAt c (r 1) j = none ∧ colAt c (r 2) j = none ∧ colAt c (r 0) (j + d) = none ∧
      colAt c (r 1) (j + d) = none ∧ colAt c (r 2) (j + d) = some a ∧
      colAt c (r 3) (j + d) = none ∧ colAt c (r 0) (j + 2 * d) = some a ∧
      (docs (r 1, j0) = some ((r 1, jPrev), (r 2, j0)) ∨
        docs (r 1, j0) = some ((r 2, j0), (r 1, jPrev))) := by
  rcases hk with hk | hk
  · obtain ⟨jp, j0, j1, j2, _, a, h1, h2, h3, h4, _, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, _, _, _, _, hd0, _⟩ := dp_full hk (h.validSpecials hm)
    exact ⟨jp, j0, j1, j2, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, hd0⟩
  · obtain ⟨jp, j0, j1, j2, a, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, _, hd0⟩ := dp2_full hk (h.validSpecials hm)
    exact ⟨jp, j0, j1, j2, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, hd0⟩

private lemma dp_hit_inBlock_and_not_border (h : ValidGridState c docs specials)
    (hext : ∀ u x, c u = some x → c₂ u = some x) {sp : SpecialConfig} (hm : sp ∈ specials)
    (hk : sp.kind = .DP ∨ sp.kind = .DP2) {w : Fin 4 × Fin n} (hhit : sp.HitsCase1 c w) :
    InBlock c w.2 ∧ ¬ ColEmpty c w.2 ∧ ¬ IsLeftBorder c₂ w.2 ∧ ¬ IsRightBorder c₂ w.2 := by
  obtain ⟨jPrev, j0, _, _, _, hjPrev_v, hj0_v, _, _, hm2, _, _, h0, _, _, _, _, _, h21, _, h02,
    hd0⟩ := dp_core h hm hk
  have hne_p := not_colEmpty_of_colAt_eq_some hm2; have hne_0 := not_colEmpty_of_colAt_eq_some h0
  have hne_1 := not_colEmpty_of_colAt_eq_some h21; have hne_2 := not_colEmpty_of_colAt_eq_some h02
  have hmid : ∀ {k : ℤ}, (w.2 : ℤ) = k → ¬ ColEmpty c k →
      ¬ ColEmpty c (k - stepDir sp.isRight) → ¬ ColEmpty c (k + stepDir sp.isRight) →
      InBlock c w.2 ∧ ¬ ColEmpty c w.2 ∧ ¬ IsLeftBorder c₂ w.2 ∧ ¬ IsRightBorder c₂ w.2 :=
    fun hw hc hm' hp' ↦ ⟨Or.inl (hw.symm ▸ hc), hw.symm ▸ hc,
      not_border_of_dir_nonempty hext (dir := sp.isRight) (hw.symm ▸ hm') (hw.symm ▸ hp')⟩
  rcases hitsCase1_dp_cases hk hhit with ⟨_, hw⟩ | hw | hw | ⟨hkD, hw⟩
  · have hj0_nb := not_border_of_dir_nonempty (fun _ _ hx ↦ hx) (dir := sp.isRight)
      (hj0_v.symm ▸ hne_p) (hj0_v.symm ▸ hne_1)
    have hjP_nb := hd0.elim (fun h' ↦ h.not_border_of_doctor_of_interior h' (Or.inl rfl) hj0_nb)
      (fun h' ↦ h.not_border_of_doctor_of_interior h' (Or.inr rfl) hj0_nb)
    rw [show w.2 = jPrev from fin_eq_of_int_eq (by omega)]
    refine ⟨Or.inl (hjPrev_v.symm ▸ hne_p), hjPrev_v.symm ▸ hne_p,
      fun hlb ↦ hjP_nb.1 ⟨Or.inl (hjPrev_v.symm ▸ hne_p), hlb.2.1,
        colEmpty_of_ext_rev hext hlb.2.2⟩, fun hrb ↦ ?_⟩
    rcases stepDir_eq_cases sp.isRight with d1 | d1
    · exact hne_0 (colEmpty_of_ext_rev hext
        (by rw [show (sp.col : ℤ) = (jPrev : ℤ) + 1 by omega]; exact hrb.2.2.1))
    · exact hjP_nb.2 ⟨Or.inl (hjPrev_v.symm ▸ hne_p), hrb.2.1, colEmpty_of_ext_rev hext hrb.2.2.1,
        fun ⟨_, he⟩ ↦ hne_0 (by rwa [show (sp.col : ℤ) = (jPrev : ℤ) - 1 by omega])⟩
  · exact hmid hw hne_0 hne_p hne_1
  · exact hmid hw hne_1 (by rwa [show (sp.col : ℤ) + stepDir sp.isRight - stepDir sp.isRight =
      sp.col by omega]) (by rwa [show (sp.col : ℤ) + stepDir sp.isRight + stepDir sp.isRight =
      (sp.col : ℤ) + 2 * stepDir sp.isRight by omega])
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩ :=
      (SpecialConfig.valid_DP_iff hkD).mp (h.validSpecials hm)
    exact hmid hw hne_2 (by rwa [show (sp.col : ℤ) + 2 * stepDir sp.isRight - stepDir sp.isRight =
      (sp.col : ℤ) + stepDir sp.isRight by omega])
      (by rw [show (sp.col : ℤ) + 2 * stepDir sp.isRight + stepDir sp.isRight =
        (sp.col : ℤ) + 3 * stepDir sp.isRight by omega]; exact not_colEmpty_of_colAt_eq_some h13)

lemma not_isSafeVertex_dp_r2_j2 {sp : SpecialConfig} {j2 : Fin n}
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂)
    (hext : ∀ u x, c u = some x → c₂ u = some x) (hk : sp.kind = .DP) (hsp : sp.Valid c docs)
    (hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight)
    (h12' : colAt c₂ (flipRow sp.hflip 1) ((sp.col : ℤ) + 2 * stepDir sp.isRight) = none)
    (h22' : colAt c₂ (flipRow sp.hflip 2) ((sp.col : ℤ) + 2 * stepDir sp.isRight) = none)
    (h32' : colAt c₂ (flipRow sp.hflip 3) ((sp.col : ℤ) + 2 * stepDir sp.isRight) = none) :
    ¬ IsSafeVertex c₂ (flipRow sp.hflip 2, j2) := by
  obtain ⟨_, _, j1, j2', j3, a, _, _, hj1_v, hj2'_v, hj3_v, _, _, _, _, _, _, _, _, _, h21, _, _,
    _, _, _, h13, _, _⟩ := dp_full hk hsp
  have : j2' = j2 := fin_eq_of_int_eq (by omega); subst j2'
  have hd := stepDir_eq_cases sp.isRight
  have hc12 : c₂ (flipRow sp.hflip 1, j2) = none := by rw [← colAt_fin c₂, hj2]; exact h12'
  have hc32 : c₂ (flipRow sp.hflip 3, j2) = none := by rw [← colAt_fin c₂, hj2]; exact h32'
  refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))
    (by rcases hd with h' | h' <;> omega) (by rcases hd with h' | h' <;> omega)
    (by rw [← colAt_fin c₂, hj2]; exact h22')
    ⟨(flipRow sp.hflip 1, j2), (flipRow sp.hflip 3, j2), flipRow_pair_ne (by decide),
      boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip),
      boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip), hc12, hc32⟩
    fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
  have hmem : ∀ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 2, j2) u → c₂ u = some x →
      u = (flipRow sp.hflip 2, j1) ∨ u = (flipRow sp.hflip 2, j3) := fun ⟨ru, ju⟩ hadj hcx ↦ by
    rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
    · dsimp only at hr hc; rw [← hc] at hcx
      rcases adj_flipRow_2_eq hr with h' | h' <;> rw [h'] at hcx <;>
        [rw [hc12] at hcx; rw [hc32] at hcx] <;> cases hcx
    · dsimp only at hj_a hr; rw [← hr]
      exact (adj_dir_fin_cases (dir := sp.isRight) (k := (sp.col : ℤ) + 2 * stepDir sp.isRight)
        (jPrev := j1) (j1 := j3) (by omega) hj2 (by omega) hj_a).imp
        (by rintro rfl; rfl) (by rintro rfl; rfl)
  have hc21 : c₂ (flipRow sp.hflip 2, j1) = some a := by
    rw [← colAt_fin c₂, hj1_v]; exact colAt_mono hext h21
  have hc23_ne : c₂ (flipRow sp.hflip 2, j3) ≠ some a := by
    rw [← colAt_fin c₂, hj3_v]
    exact colAt_adj_vert_ne hc₂ (case1_adj_flipRow_12 sp.hflip) (colAt_mono hext h13)
  rcases hmem u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hmem u₂ hu₂ hcu₂ with rfl | rfl <;> simp_all

lemma dp2_r1_j1_unsafe_and_r0_not_doc (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .DP2) {j1 : Fin n}
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight) :
    ¬ IsSafeVertex c (flipRow sp.hflip 1, j1) ∧ ¬ IsDoctor docs (flipRow sp.hflip 0, j1) := by
  obtain ⟨_, j0, j1', j2, a, b, hab, _, hj0_v, hj1'_v, hj2_v, _, _, _, _, _, h1, _, h01, h11, h21,
    _, _, h12, hd0⟩ := dp2_full hk (h.validSpecials hm)
  have : j1' = j1 := fin_eq_of_int_eq (by omega); subst j1'
  have hd := stepDir_eq_cases sp.isRight
  have hc01 : c (flipRow sp.hflip 0, j1) = none := by rw [← colAt_fin c, hj1]; exact h01
  have hc21 : c (flipRow sp.hflip 2, j1) = some a := by rw [← colAt_fin c, hj1]; exact h21
  have hc10 : c (flipRow sp.hflip 1, j0) = none := by rw [← colAt_fin c, hj0_v]; exact h1
  have hc12 : c (flipRow sp.hflip 1, j2) = some b := by rw [← colAt_fin c, hj2_v]; exact h12
  have hnb11 : ∀ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j1) u →
      u = (flipRow sp.hflip 0, j1) ∨ u = (flipRow sp.hflip 2, j1) ∨
      u = (flipRow sp.hflip 1, j0) ∨ u = (flipRow sp.hflip 1, j2) := fun _ ↦
    adj_r1_cases (dir := sp.isRight) (k := (sp.col : ℤ) + stepDir sp.isRight) (by omega) hj1
      (by omega)
  refine ⟨?_, ?_⟩
  · refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
      (by rcases hd with h' | h' <;> omega) (by rcases hd with h' | h' <;> omega)
      (by rw [← colAt_fin c, hj1]; exact h11)
      ⟨(flipRow sp.hflip 0, j1), (flipRow sp.hflip 1, j0), flipRow_pair_ne (by decide),
        boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip),
        boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)), hc01, hc10⟩
      fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
    have hcol : ∀ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j1) u → c u = some x →
        u = (flipRow sp.hflip 2, j1) ∨ u = (flipRow sp.hflip 1, j2) := fun u hadj hcx ↦ by
      rcases hnb11 u hadj with rfl | rfl | rfl | rfl <;>
        [exact absurd hcx (by simp [hc01]); exact Or.inl rfl;
         exact absurd hcx (by simp [hc10]); exact Or.inr rfl]
    rcases hcol u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hcol u₂ hu₂ hcu₂ with rfl | rfl <;> simp_all
  · rintro ⟨⟨rp, jp⟩, d₁, d₂, hp, hveq⟩
    obtain ⟨hp_ns, hd_ne, ha1, ha2, hcd1, hcd2, hs1, hs2⟩ := h.validDocs.1 (rp, jp) d₁ d₂ hp
    have hp_eq : (rp, jp) = (flipRow sp.hflip 1, j1) := by
      rcases boxProd_adj.mp (hveq.elim (· ▸ ha1) (· ▸ ha2)).symm with ⟨hr, hc⟩ | ⟨_, hr⟩
      · dsimp only at hr hc; exact Prod.ext (adj_flipRow_0_eq hr) hc.symm
      · dsimp only at hr
        exact False.elim (hp_ns (hr ▸ isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl)))
    rw [hp_eq] at ha1 ha2
    have hns10 := not_safe_of_docs_or h.validDocs hd0
    have hdoc_eq : ∀ d', (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j1) d' →
        c d' = none → IsSafeVertex c d' → d' = (flipRow sp.hflip 0, j1) := fun d' ha hcn hsd ↦ by
      rcases hnb11 d' ha with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; simp_all)
    exact hd_ne ((hdoc_eq d₁ ha1 hcd1 hs1).trans (hdoc_eq d₂ ha2 hcd2 hs2).symm)

lemma dp_r1_j1_unsafe (h : ValidGridState c docs specials) {sp : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2) {j1 : Fin n}
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight) :
    ¬ IsSafeVertex c (flipRow sp.hflip 1, j1) := by
  rcases hk with hk | hk
  · obtain ⟨_, _, j1', _, _, _, _, _, hj1', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, hd1⟩ := dp_full hk (h.validSpecials hm)
    rw [show j1 = j1' from fin_eq_of_int_eq (by omega)]; exact not_safe_of_docs_or h.validDocs hd1
  · exact (dp2_r1_j1_unsafe_and_r0_not_doc h hm hk hj1).1

lemma not_isDoctor_dp_r3_j1 (h : ValidGridState c docs specials) {sp : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2) {j1 : Fin n}
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight) :
    ¬ IsDoctor docs (flipRow sp.hflip 3, j1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h21, _, _, _⟩ := dp_core h hm hk
  refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ Or.inl ?_
  rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨_, hr⟩
  · dsimp only at hr hc; rw [adj_flipRow_3_eq hr, ← hc]
    exact isSafeVertex_of_isSome (by rw [← colAt_fin c, hj1, h21]; rfl)
  · dsimp only at hr; rw [← hr]; exact isSafeVertex_of_flip_row c sp.hflip ju (Or.inr rfl)

lemma not_isDoctor_update_none_r3 {docs' : DoctorMap n} (hvd : ValidDoctorMap c₂ docs')
    (hf : Bool) (k : Fin n) :
    ¬ IsDoctor (Function.update docs' (flipRow hf 2, k) none) (flipRow hf 3, k) := by
  rintro ⟨⟨rq, jq⟩, d₁, d₂, hq, hveq⟩
  have hne : (rq, jq) ≠ (flipRow hf 2, k) := fun h' ↦ by
    rw [h', Function.update_self] at hq; cases hq
  rw [Function.update_of_ne hne] at hq
  obtain ⟨hns, _, ha1, ha2, _⟩ := hvd.1 (rq, jq) d₁ d₂ hq
  rcases boxProd_adj.mp (hveq.elim (· ▸ ha1) (· ▸ ha2)).symm with ⟨hr, hc⟩ | ⟨_, hr⟩
  · dsimp only at hr hc; exact hne (Prod.ext (adj_flipRow_3_eq hr) hc.symm)
  · dsimp only at hr; exact hns (hr ▸ isSafeVertex_of_flip_row c₂ hf jq (Or.inr rfl))

lemma isLegalColorMove_r0_j1 {vB : Fin 4 × Fin n} {aB a x : Fin 4} {hf isRight : Bool}
    {col : ℕ} {j0 j1 j2 : Fin n} (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hj0 : (j0 : ℤ) = (col : ℤ)) (hj1 : (j1 : ℤ) = (col : ℤ) + stepDir isRight)
    (hj2 : (j2 : ℤ) = (col : ℤ) + 2 * stepDir isRight)
    (h0 : colAt c (flipRow hf 0) col = some a)
    (h01 : colAt c (flipRow hf 0) ((col : ℤ) + stepDir isRight) = none)
    (h11 : colAt c (flipRow hf 1) ((col : ℤ) + stepDir isRight) = none)
    (h02 : colAt c (flipRow hf 0) ((col : ℤ) + 2 * stepDir isRight) = some a)
    (hx_ne : x ≠ a) (hvB01 : vB ≠ (flipRow hf 0, j1)) (hvB11 : vB ≠ (flipRow hf 1, j1)) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB))
      (flipRow hf 0, j1) x := by
  have hext1 := ext_of_move hB
  refine ⟨upd_eq_none_of_colAt h01 hj1 hvB01.symm, fun ⟨ru, ju⟩ hadj hcu ↦ ?_⟩
  rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
  · dsimp only at hr hc; rw [adj_flipRow_0_eq hr, ← hc,
      upd_eq_none_of_colAt h11 hj1 hvB11.symm] at hcu; cases hcu
  · dsimp only at hj_a hr; rw [← hr] at hcu
    rcases adj_dir_fin_cases (dir := isRight) (k := (col : ℤ) + stepDir isRight)
        (jPrev := j0) (j1 := j2) (by omega) hj1 (by omega) hj_a with rfl | rfl <;>
      [rw [← colAt_fin (Function.update c vB (some aB)), hj0, colAt_mono hext1 h0] at hcu;
       rw [← colAt_fin (Function.update c vB (some aB)), hj2, colAt_mono hext1 h02] at hcu] <;>
      exact hx_ne (Option.some.inj hcu).symm

/-! ### 2. Universal Disjointness, Survival, and General Step Assembly -/

private lemma dp_eq_of_col_eq (h : ValidGridState c docs specials) {sp sp' : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    (hm' : sp' ∈ specials) (hk' : sp'.kind = .DP ∨ sp'.kind = .DP2)
    (hcol : sp'.col = sp.col) : sp' = sp := by
  obtain ⟨jPrev, j0, _, _, _, hjPrev_v, hj0_v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd0⟩ :=
    dp_core h hm hk
  obtain ⟨jPrev', j0', _, _, _, hjPrev'_v, hj0'_v, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hd0'⟩ := dp_core h hm' hk'
  have : j0' = j0 := fin_eq_of_int_eq (by omega); subst j0'
  have hfeq : sp'.hflip = sp.hflip := by
    by_contra hnf; rw [(flipRow_ne_of_ne hnf).1] at hd0'
    exact not_safe_of_docs_or h.validDocs hd0' (hd0.elim
      (fun h' ↦ (h.validDocs.1 _ _ _ h').2.2.2.2.2.2.2)
      (fun h' ↦ (h.validDocs.1 _ _ _ h').2.2.2.2.2.2.1))
  rw [hfeq] at hd0'
  have hjPrev_eq : jPrev' = jPrev := by
    rcases hd0 with h1 | h1 <;> rcases hd0' with h2 | h2 <;> rw [h1] at h2 <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at h2 <;>
      first | exact h2.1.2.symm | exact h2.2.2.symm |
        exact absurd ((flipRow_inj sp.hflip).mp h2.1.1) (by decide)
  have hr_eq : sp'.isRight = sp.isRight := by
    have hv : (jPrev' : ℤ) = (jPrev : ℤ) := congrArg (fun x : Fin n ↦ (x : ℤ)) hjPrev_eq
    cases h1 : sp'.isRight <;> cases h2 : sp.isRight <;> simp_all <;> omega
  have hkeq : sp'.kind = sp.kind := by
    rcases hk with hk1 | hk1 <;> rcases hk' with hk2 | hk2
    · exact hk2.trans hk1.symm
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩ :=
        (SpecialConfig.valid_DP_iff hk1).mp (h.validSpecials hm)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h12', _⟩ :=
        (SpecialConfig.valid_DP2_iff hk2).mp (h.validSpecials hm')
      rw [hfeq, hcol, hr_eq, h12] at h12'; cases h12'
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, _⟩ :=
        (SpecialConfig.valid_DP2_iff hk1).mp (h.validSpecials hm)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12', _⟩ :=
        (SpecialConfig.valid_DP_iff hk2).mp (h.validSpecials hm')
      rw [hfeq, hcol, hr_eq, h12] at h12'; cases h12'
    · exact hk2.trans hk1.symm
  cases sp; cases sp'; dsimp only at hkeq hcol hfeq hr_eq; subst hkeq hcol hfeq hr_eq; rfl

private lemma dp_disjoint_dp_core (h : ValidGridState c docs specials) {sp sp' : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    (hm' : sp' ∈ specials) (hk' : sp'.kind = .DP ∨ sp'.kind = .DP2) (hne : sp' ≠ sp)
    {w : Fin 4 × Fin n} (hw_none : c w = none) (hw_hit : sp.HitsCase1 c w)
    (hhit' : (w.1 = flipRow sp'.hflip 1 ∧ (w.2 : ℤ) = (sp'.col : ℤ) - stepDir sp'.isRight) ∨
      (w.2 : ℤ) = (sp'.col : ℤ) ∨ (w.2 : ℤ) = (sp'.col : ℤ) + stepDir sp'.isRight) : False := by
  obtain ⟨jPrev, j0, j1, _, _, hjPrev_v, hj0_v, hj1_v, _, hm2, _, hsafe, h0, _, _, _, _, _,
    h21, _, h02, hd0⟩ := dp_core h hm hk
  obtain ⟨jPrev', j0', j1', _, _, hjPrev'_v, hj0'_v, hj1'_v, _, _, _, _, h0', h3', h1', h2', h01',
    h11', _, h31', _, hd0'⟩ := dp_core h hm' hk'
  have hw_cases := hitsCase1_dp_cases hk hw_hit
  rcases hhit' with ⟨hr1', hw'⟩ | hw' | hw'
  · have hweq' : w = (flipRow sp'.hflip 1, jPrev') := pair_eq_of_int hr1' (by omega)
    obtain ⟨d₁', d₂', hp', hwd'⟩ : ∃ d₁' d₂', docs (flipRow sp'.hflip 1, j0') = some (d₁', d₂') ∧
        (w = d₁' ∨ w = d₂') := by
      rw [hweq']; exact hd0'.elim (⟨_, _, ·, Or.inl rfl⟩) (⟨_, _, ·, Or.inr rfl⟩)
    have hwr12 := hr1'.symm ▸ flipRow_mid_mem sp'.hflip sp.hflip 1 (Or.inl rfl)
    rcases hw_cases with ⟨hr1, hw⟩ | hw | hw | ⟨hkD, hw⟩
    · have hpeq := validDocs_patient_eq_of_doc_pair h.validDocs hd0 hp'
        (hwd'.imp (·.symm.trans (pair_eq_of_int (j := jPrev) hr1 (by omega)))
          (fun h2 ↦ Or.inl (h2.symm.trans (pair_eq_of_int (j := jPrev) hr1 (by omega)))))
      exact hne (dp_eq_of_col_eq h hm hk hm' hk' (by have := snd_int_eq hpeq; omega))
    · rcases hwr12 with hr1 | hr2
      · exact h.validDocs.not_isDoctor_of_not_safe
          ((pair_eq_of_int (j := j0) hr1 (by omega)).symm ▸ not_safe_of_docs_or h.validDocs hd0)
          ⟨_, _, _, hp', hwd'⟩
      · have hpeq := validDocs_patient_eq_of_doc_pair h.validDocs hd0 hp'
          (Or.inr (Or.inr (hwd'.imp (·.symm.trans (pair_eq_of_int (j := j0) hr2 (by omega)))
            (·.symm.trans (pair_eq_of_int (j := j0) hr2 (by omega))))))
        exact hne (dp_eq_of_col_eq h hm hk hm' hk' (by have := snd_int_eq hpeq; omega))
    · have hr1 : w.1 = flipRow sp.hflip 1 := hwr12.resolve_right fun hr2 ↦ by
        rw [pair_eq_of_int (j := j1) hr2 (by omega), ← colAt_fin c, hj1_v, h21] at hw_none
        cases hw_none
      exact h.validDocs.not_isDoctor_of_not_safe
        ((pair_eq_of_int (j := j1) hr1 (by omega)).symm ▸ dp_r1_j1_unsafe h hm hk hj1_v)
        ⟨_, _, _, hp', hwd'⟩
    · obtain ⟨_, _, _, j2D, _, _, _, _, _, hj2D_v, _, _, _, _, _, _, _, _, _, _, _, _, _,
        h12D, h22D, h32D, _, _, hd1D⟩ := dp_full hkD (h.validSpecials hm)
      rcases hwr12 with hr1 | hr2
      · have hpeq := validDocs_patient_eq_of_doc_pair h.validDocs hd1D hp'
          (Or.inr (Or.inr (hwd'.imp (·.symm.trans (pair_eq_of_int (j := j2D) hr1 (by omega)))
            (·.symm.trans (pair_eq_of_int (j := j2D) hr1 (by omega))))))
        exact colAt_mid_contra (Or.inr rfl)
          ((show (sp'.col : ℤ) = (sp.col : ℤ) + stepDir sp.isRight by
            have := snd_int_eq hpeq; omega) ▸ h21) h1' h2'
      · exact h.validDocs.not_isDoctor_of_not_safe
          ((pair_eq_of_int (j := j2D) hr2 (by omega)).symm ▸
            not_isSafeVertex_dp_r2_j2 h.proper (fun _ _ hx ↦ hx) hkD (h.validSpecials hm) hj2D_v
              h12D h22D h32D) ⟨_, _, _, hp', hwd'⟩
  · rcases hw_cases with ⟨_, hw⟩ | hw | hw | ⟨hkD, hw⟩
    · exact colAt_mid_contra (Or.inr rfl)
        (by rwa [show (sp.col : ℤ) - stepDir sp.isRight = (sp'.col : ℤ) by omega] at hm2) h1' h2'
    · exact hne (dp_eq_of_col_eq h hm hk hm' hk' (by omega))
    · exact colAt_mid_contra (Or.inr rfl)
        (by rwa [show (sp.col : ℤ) + stepDir sp.isRight = (sp'.col : ℤ) by omega] at h21) h1' h2'
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h32D, _⟩ :=
        (SpecialConfig.valid_DP_iff hkD).mp (h.validSpecials hm)
      exact colAt_ends_contra (Or.inr rfl) h0' h3'
        (by rwa [show (sp.col : ℤ) + 2 * stepDir sp.isRight = (sp'.col : ℤ) by omega] at h32D)
  · rcases hw_cases with ⟨_, hw⟩ | hw | hw | ⟨_, hw⟩
    · have hfeq : sp'.hflip = sp.hflip := by
        by_contra hnf; rw [(flipRow_ne_of_ne hnf).1, show (sp'.col : ℤ) + stepDir sp'.isRight =
          (sp.col : ℤ) - stepDir sp.isRight by omega, hm2] at h11'; cases h11'
      have hns' := dp_r1_j1_unsafe h hm' hk' hj1'_v
      rw [hfeq, show j1' = jPrev from fin_eq_of_int_eq (by omega)] at hns'; exact hns' hsafe
    · exact colAt_end_contra (Or.inl rfl)
        (by rwa [show (sp.col : ℤ) = (sp'.col : ℤ) + stepDir sp'.isRight by omega] at h0) h01' h31'
    · have hfeq : sp'.hflip = sp.hflip := by
        by_contra hnf; rw [(flipRow_ne_of_ne hnf).1, show (sp'.col : ℤ) + stepDir sp'.isRight =
          (sp.col : ℤ) + stepDir sp.isRight by omega, h21] at h11'; cases h11'
      by_cases hreq : sp'.isRight = sp.isRight
      · exact hne (dp_eq_of_col_eq h hm hk hm' hk' (by rw [hreq] at hw'; omega))
      · have hcol_j2 : (sp'.col : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := by
          cases h1 : sp'.isRight <;> cases h2 : sp.isRight <;> simp_all <;> omega
        rcases hk with hk1 | hk1
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h32D, _⟩ :=
            (SpecialConfig.valid_DP_iff hk1).mp (h.validSpecials hm)
          rw [hfeq, hcol_j2, h32D] at h3'; cases h3'
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h12D, _⟩ :=
            (SpecialConfig.valid_DP2_iff hk1).mp (h.validSpecials hm)
          rw [hfeq, hcol_j2, h12D] at h1'; cases h1'
    · exact colAt_end_contra (Or.inl rfl) (by rwa [show (sp.col : ℤ) + 2 * stepDir sp.isRight =
        (sp'.col : ℤ) + stepDir sp'.isRight by omega] at h02) h01' h31'

private lemma dp_disjoint_lambda (h : ValidGridState c docs specials) {sp sp' : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    (hm' : sp' ∈ specials) (hkl : sp'.kind.IsLambda)
    {w : Fin 4 × Fin n} (hw_hit : sp.HitsCase1 c w) :
    ¬ sp'.HitsCase1 c w ∧ (w.2 : ℤ) ≠ (sp'.col : ℤ) - 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hm2, _, _, h0, h3, _, _, _, _, h21, _, h02, _⟩ :=
    dp_core h hm hk
  obtain ⟨hw_in, hw_ne, hw_nlb, hw_nrb⟩ :=
    dp_hit_inBlock_and_not_border h (fun _ _ hx ↦ hx) hm hk hw_hit
  have hsp' := h.validSpecials hm'
  have hbasic : 2 ≤ sp'.col → sp'.col + 1 < n → ColEmpty c ((sp'.col : ℤ) - 1) →
      ((w.2 : ℤ) = sp'.col ∨ (w.2 : ℤ) = (sp'.col : ℤ) - 1 ∨ (w.2 : ℤ) = (sp'.col : ℤ) - 2 →
        False) ∧ (w.2 : ℤ) ≠ (sp'.col : ℤ) - 2 := fun h2le hlt hemp' ↦ by
    have hm2_ne : (w.2 : ℤ) ≠ (sp'.col : ℤ) - 2 := fun hcol ↦ by
      by_cases hleft : 0 < w.2.val ∧ ColEmpty c ((w.2 : ℤ) - 1)
      · exact hw_nlb ⟨hw_in, hleft.1, hleft.2⟩
      · exact hw_nrb ⟨hw_in, by omega,
          by rwa [show (w.2 : ℤ) + 1 = (sp'.col : ℤ) - 1 by omega], hleft⟩
    refine ⟨?_, hm2_ne⟩; rintro (hcj | hcm1 | hcm2)
    · exact hw_nlb ⟨hw_in, by omega, by rwa [show (w.2 : ℤ) - 1 = (sp'.col : ℤ) - 1 by omega]⟩
    · exact hw_ne (by rwa [hcm1])
    · exact hm2_ne hcm2
  have hp1_contra : ∀ (hlt' : sp'.col + 1 < n), (w.2 : ℤ) = (sp'.col : ℤ) + 1 →
      colAt c (flipRow sp'.hflip 0) ((sp'.col : ℤ) + 1) = none →
      colAt c (flipRow sp'.hflip 1) ((sp'.col : ℤ) + 1) = none →
      colAt c (flipRow sp'.hflip 2) ((sp'.col : ℤ) + 1) = none →
      (docs (flipRow sp'.hflip 1, ⟨sp'.col + 1, hlt'⟩) =
        some ((flipRow sp'.hflip 0, ⟨sp'.col + 1, hlt'⟩),
          (flipRow sp'.hflip 2, ⟨sp'.col + 1, hlt'⟩)) ∨
       docs (flipRow sp'.hflip 1, ⟨sp'.col + 1, hlt'⟩) =
        some ((flipRow sp'.hflip 2, ⟨sp'.col + 1, hlt'⟩),
          (flipRow sp'.hflip 0, ⟨sp'.col + 1, hlt'⟩))) → False :=
      fun hlt' hcp1 hp0' hp1' hp2' hdocs1' ↦ by
    rcases hitsCase1_dp_cases hk hw_hit with ⟨_, hw⟩ | hw | hw | ⟨hkD, hw⟩
    · exact colAt_mid_contra (Or.inr rfl)
        (by rwa [show (sp.col : ℤ) - stepDir sp.isRight = (sp'.col : ℤ) + 1 by omega] at hm2)
        hp1' hp2'
    · exact colAt_ends_contra (Or.inl rfl)
        (by rwa [show (sp.col : ℤ) = (sp'.col : ℤ) + 1 by omega] at h0)
        (by rwa [show (sp.col : ℤ) = (sp'.col : ℤ) + 1 by omega] at h3) hp0'
    · exact colAt_mid_contra (Or.inr rfl)
        (by rwa [show (sp.col : ℤ) + stepDir sp.isRight = (sp'.col : ℤ) + 1 by omega] at h21)
        hp1' hp2'
    · obtain ⟨_, _, _, j2D, _, _, _, _, _, hj2D_v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, hd1D⟩ := dp_full hkD (h.validSpecials hm)
      have hfn : sp'.hflip ≠ sp.hflip := fun hfeq ↦ by
        rw [hfeq, show (sp'.col : ℤ) + 1 = (sp.col : ℤ) + 2 * stepDir sp.isRight by omega,
          h02] at hp0'; cases hp0'
      rw [show (⟨sp'.col + 1, hlt'⟩ : Fin n) = j2D from
        fin_eq_of_int_eq (by rw [hj2D_v]; simp [Nat.cast_add]; omega),
        (flipRow_ne_of_ne hfn.symm).1.symm, (flipRow_ne_of_ne hfn).1] at hdocs1'
      exact flipRow_pair_ne (hf := sp.hflip) (i := 2) (k := 1) (by decide) (hdocs1'.elim
        (validDocs_patient_eq_of_doc_pair h.validDocs hd1D · (Or.inr (Or.inr (Or.inr rfl))))
        (validDocs_patient_eq_of_doc_pair h.validDocs hd1D · (Or.inr (Or.inr (Or.inl rfl)))))
  cases hk' : sp'.kind
  · exact False.elim (SpecialKind.isLambda_D (hk' ▸ hkl))
  · exact False.elim (SpecialKind.isLambda_DP (hk' ▸ hkl))
  · exact False.elim (SpecialKind.isLambda_DP2 (hk' ▸ hkl))
  · obtain ⟨hb', _, _, _, _, _, _, _, hemp', _⟩ := (SpecialConfig.valid_L_iff hk').mp hsp'
    obtain ⟨hb1, hb2⟩ := hbasic hb'.1 hb'.2 hemp'
    exact ⟨fun hh ↦ hb1 (((SpecialConfig.hitsCase1_L_iff hk').mp hh).imp id (·.imp id And.left)),
      hb2⟩
  · obtain ⟨hb', _, _, _, _, _, _, _, hemp', _⟩ := (SpecialConfig.valid_L2_iff hk').mp hsp'
    obtain ⟨hb1, hb2⟩ := hbasic (by omega) hb'.2 hemp'
    exact ⟨fun hh ↦ hb1 (((SpecialConfig.hitsCase1_L2_iff hk').mp hh).imp id (·.imp id And.left)),
      hb2⟩
  · obtain ⟨hb', _, _, _, _, _, _, _, hemp', _, _, _, _, _, _, _, p0, p1, p2, _, _, hd1'⟩ :=
      (SpecialConfig.valid_LP_iff hk').mp hsp'
    obtain ⟨hb1, hb2⟩ := hbasic hb'.1 (by omega) hemp'
    exact ⟨fun hh ↦ ((SpecialConfig.hitsCase1_LP_iff hk').mp hh).elim
      (fun c0 ↦ hp1_contra (by omega) c0 p0 p1 p2 hd1')
      (fun h' ↦ hb1 (h'.imp id (·.imp id And.left))), hb2⟩
  · obtain ⟨hb', _, _, _, _, _, _, _, hemp', _, _, _, _, _, _, _, p0, p1, p2, _, _, hd1'⟩ :=
      (SpecialConfig.valid_LP2_iff hk').mp hsp'
    obtain ⟨hb1, hb2⟩ := hbasic (by omega) (by omega) hemp'
    exact ⟨fun hh ↦ ((SpecialConfig.hitsCase1_LP2_iff hk').mp hh).elim
      (fun c0 ↦ hp1_contra (by omega) c0 p0 p1 p2 hd1')
      (fun h' ↦ hb1 (h'.imp id (·.imp id And.left))), hb2⟩

private lemma dp_disjoint_other (h : ValidGridState c docs specials) {sp sp' : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    (hm' : sp' ∈ specials) (hne : sp' ≠ sp)
    {w : Fin 4 × Fin n} (hw_none : c w = none) (hw_hit : sp.HitsCase1 c w) :
    ¬ sp'.HitsCase1 c w ∧ ¬ (sp'.kind.IsLambda ∧ (w.2 : ℤ) = (sp'.col : ℤ) - 2) := by
  by_cases hkl : sp'.kind.IsLambda
  · obtain ⟨h1, h2⟩ := dp_disjoint_lambda h hm hk hm' hkl hw_hit; exact ⟨h1, fun ⟨_, hc⟩ ↦ h2 hc⟩
  obtain ⟨jPrev, j0, j1, j2, _, hjPrev_v, hj0_v, hj1_v, hj2_v, hm2, _, _, h0, h3, h1, h2, _, _,
    h21, _, h02, hd0⟩ := dp_core h hm hk
  have hd := stepDir_eq_cases sp.isRight
  have hw_cases := hitsCase1_dp_cases hk hw_hit; have hsp' := h.validSpecials hm'
  refine ⟨?_, fun ⟨hl, _⟩ ↦ hkl hl⟩
  cases hk' : sp'.kind
  · rw [SpecialConfig.hitsCase1_D_iff hk']; rw [SpecialConfig.valid_D_iff hk'] at hsp'
    obtain ⟨_, _, _, _, _, h2', h01', _, h21', h31', _, h12', _, _, _, _, _⟩ := hsp'
    rintro (h1c | h2c)
    · rcases hw_cases with ⟨hr1, hw⟩ | hw | hw | ⟨_, hw⟩
      · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inl h1c)
          ((pair_eq_of_int (j := jPrev) hr1 (by omega)).symm ▸ (isDoctor_of_docs_or hd0).1)
      · exact colAt_end_contra (Or.inl rfl) (by rwa [show (sp.col : ℤ) =
          (sp'.col : ℤ) + 1 by omega] at h0) h01' h31'
      · have hfn : sp'.hflip ≠ sp.hflip := fun hfeq ↦ by
          rw [hfeq, show (sp'.col : ℤ) + 1 = (sp.col : ℤ) + stepDir sp.isRight by omega,
            h21] at h21'; cases h21'
        rcases hd with d1 | d1
        · rw [(flipRow_ne_of_ne hfn.symm).1.symm, show (sp'.col : ℤ) = sp.col by omega, h1] at h2'
          cases h2'
        · rw [(flipRow_ne_of_ne hfn).1, show (sp'.col : ℤ) + 2 = sp.col by omega, h2] at h12'
          cases h12'
      · exact colAt_end_contra (Or.inl rfl) (by rwa [show (sp.col : ℤ) + 2 * stepDir sp.isRight =
          (sp'.col : ℤ) + 1 by omega] at h02) h01' h31'
    · rcases hw_cases with ⟨hr1, hw⟩ | hw | hw | ⟨hkD, hw⟩
      · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inr h2c)
          ((pair_eq_of_int (j := jPrev) hr1 (by omega)).symm ▸ (isDoctor_of_docs_or hd0).1)
      · exact not_colEmpty_adj_of_dir (dir := sp.isRight) (k := j0) (hj0_v.symm ▸ hm2)
          (hj0_v.symm ▸ h21) (Or.inr (by rwa [show (j0 : ℤ) + 1 = (sp'.col : ℤ) + 3 by omega]))
      · exact not_colEmpty_adj_of_dir (dir := sp.isRight) (k := j1)
          (by rw [show (j1 : ℤ) - stepDir sp.isRight = sp.col by omega]; exact h0)
          (by rw [show (j1 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 2 * stepDir sp.isRight by
                rcases hd with d1 | d1 <;> omega]; exact h02)
          (Or.inr (by rwa [show (j1 : ℤ) + 1 = (sp'.col : ℤ) + 3 by omega]))
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩ :=
          (SpecialConfig.valid_DP_iff hkD).mp (h.validSpecials hm)
        exact not_colEmpty_adj_of_dir (dir := sp.isRight) (k := j2)
          (by rw [show (j2 : ℤ) - stepDir sp.isRight = (sp.col : ℤ) + stepDir sp.isRight by
                rcases hd with d1 | d1 <;> omega]; exact h21)
          (by rw [show (j2 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 3 * stepDir sp.isRight by
                rcases hd with d1 | d1 <;> omega]; exact h13)
          (Or.inr (by rwa [show (j2 : ℤ) + 1 = (sp'.col : ℤ) + 3 by omega]))
  · intro hh
    by_cases hw' : (w.2 : ℤ) = (sp'.col : ℤ) + 2 * stepDir sp'.isRight
    swap
    · exact dp_disjoint_dp_core h hm hk hm' (Or.inl hk') hne hw_none hw_hit
        (((SpecialConfig.hitsCase1_DP_iff hk').mp hh).imp id (·.imp id (·.resolve_right hw')))
    obtain ⟨_, _, j1', j2', _, _, _, _, hj1'_v, hj2'_v, _, _, _, _, _, _, _, _, _, _, _, _,
      h02', h12', h22', h32', _, _, hd1'⟩ := dp_full hk' hsp'
    rcases hw_cases with ⟨_, hw⟩ | hw | hw | ⟨hkD, hw⟩
    · exact colAt_mid_contra (Or.inr rfl) (by rwa [show (sp.col : ℤ) - stepDir sp.isRight =
        (sp'.col : ℤ) + 2 * stepDir sp'.isRight by omega] at hm2) h12' h22'
    · exact colAt_ends_contra (Or.inr rfl)
        (by rwa [show (sp.col : ℤ) = (sp'.col : ℤ) + 2 * stepDir sp'.isRight by omega] at h0)
        (by rwa [show (sp.col : ℤ) = (sp'.col : ℤ) + 2 * stepDir sp'.isRight by omega] at h3) h32'
    · exact colAt_mid_contra (Or.inr rfl) (by rwa [show (sp.col : ℤ) + stepDir sp.isRight =
        (sp'.col : ℤ) + 2 * stepDir sp'.isRight by omega] at h21) h12' h22'
    · obtain ⟨_, _, j1D, j2D, _, _, _, _, hj1D_v, hj2D_v, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, h32D, _, _, hd1D⟩ := dp_full hkD (h.validSpecials hm)
      have hfeq : sp'.hflip = sp.hflip := by
        by_contra hnf; rw [(flipRow_ne_of_ne hnf).2, show (sp'.col : ℤ) + 2 * stepDir sp'.isRight =
          (sp.col : ℤ) + 2 * stepDir sp.isRight by omega, h32D] at h02'; cases h02'
      rw [hfeq, show j2' = j2D from fin_eq_of_int_eq (by omega)] at hd1'
      have hj1_eq := snd_int_eq (hd1'.elim
        (validDocs_patient_eq_of_doc_pair h.validDocs hd1D · (Or.inr (Or.inr (Or.inr rfl))))
        (validDocs_patient_eq_of_doc_pair h.validDocs hd1D · (Or.inr (Or.inr (Or.inl rfl)))))
      exact hne (dp_eq_of_col_eq h hm hk hm' (Or.inl hk') (by
        cases h1 : sp'.isRight <;> cases h2 : sp.isRight <;> simp_all <;> omega))
  · rw [SpecialConfig.hitsCase1_DP2_iff hk']
    exact dp_disjoint_dp_core h hm hk hm' (Or.inr hk') hne hw_none hw_hit
  all_goals exact False.elim (hkl (by simp [hk']))

private lemma specialConfig_valid_of_docs_transfer {docs_tmp docs₁ : DoctorMap n}
    {sp' : SpecialConfig} (hval_orig : sp'.Valid c docs) (hval : sp'.Valid c₂ docs_tmp)
    (hagree : ∀ v : Fin 4 × Fin n, sp'.HitsCase1 c v → docs₁ v = docs_tmp v)
    (hdoc_emp : ∀ v : Fin 4 × Fin n,
      (ColEmpty c₂ ((v.2 : ℤ) - 1) ∨ ColEmpty c₂ ((v.2 : ℤ) + 1)) →
      IsDoctor docs₁ v → IsDoctor docs v) : sp'.Valid c₂ docs₁ := by
  have hm2 : ∀ {col : ℕ} (h2 : 2 ≤ col) (hlt : col < n), ColEmpty c₂ ((col : ℤ) - 1) →
      ColEmpty c₂ (((⟨col - 2, by omega⟩ : Fin n) : ℤ) + 1) := fun {col} h2 _ he ↦ by
    rwa [show ((⟨col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (col : ℤ) - 1 by dsimp; omega]
  have hnd_m1 : ∀ {r : Fin 4} {k : Fin n}, ColEmpty c₂ ((k : ℤ) - 1) → ¬ IsDoctor docs (r, k) →
      ¬ IsDoctor docs₁ (r, k) := fun he hnd hd ↦ hnd (hdoc_emp _ (Or.inl he) hd)
  have hnd_p1 : ∀ {r : Fin 4} {k : Fin n}, ColEmpty c₂ ((k : ℤ) + 1) → ¬ IsDoctor docs (r, k) →
      ¬ IsDoctor docs₁ (r, k) := fun he hnd hd ↦ hnd (hdoc_emp _ (Or.inr he) hd)
  cases hk' : sp'.kind
  · rw [SpecialConfig.valid_D_iff hk'] at hval_orig hval ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd0₀, hd2₀⟩ := hval_orig
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, _, _⟩ := hval
    have he3' : ColEmpty c₂ (((⟨sp'.col + 2, by omega⟩ : Fin n) : ℤ) + 1) := by
      simpa [Nat.cast_add, add_assoc] using he3
    exact ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3,
      hnd_p1 he3' hd0₀, hnd_p1 he3' hd2₀⟩
  · rw [SpecialConfig.valid_DP_iff hk'] at hval ⊢
    obtain ⟨hb, a, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, h13,
      hd0, hd1⟩ := hval
    have hd := stepDir_eq_cases sp'.isRight
    exact ⟨hb, a, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, h13,
      by rwa [hagree _ ((SpecialConfig.hitsCase1_DP_iff hk').mpr (Or.inr (Or.inl rfl)))],
      by rwa [hagree _ ((SpecialConfig.hitsCase1_DP_iff hk').mpr (Or.inr (Or.inr (Or.inl
        (by dsimp only; exact Int.toNat_of_nonneg (by rcases hd with h' | h' <;> omega))))))]⟩
  · rw [SpecialConfig.valid_DP2_iff hk'] at hval ⊢
    obtain ⟨hb, a, b, hab, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩ := hval
    exact ⟨hb, a, b, hab, hm2, hm1, hs, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12,
      by rwa [hagree _ ((SpecialConfig.hitsCase1_DP2_iff hk').mpr (Or.inr (Or.inl rfl)))]⟩
  · rw [SpecialConfig.valid_L_iff hk'] at hval_orig hval ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd1₀, hd0₀, hd2₀, _⟩ := hval_orig
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, _, _, _, hm0, hm2', hp1⟩ := hval
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hnd_m1 he hd1₀,
      hnd_p1 (hm2 hb.1 (by omega) he) hd0₀, hnd_p1 (hm2 hb.1 (by omega) he) hd2₀, hm0, hm2', hp1⟩
  · rw [SpecialConfig.valid_L2_iff hk'] at hval_orig hval ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd1₀, hd0₀, hd2₀, _⟩ := hval_orig
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, _, _, _, hne3, hc2, hp1⟩ := hval
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hnd_m1 he hd1₀,
      hnd_p1 (hm2 (by omega) (by omega) he) hd0₀, hnd_p1 (hm2 (by omega) (by omega) he) hd2₀,
      hne3, hc2, hp1⟩
  · rw [SpecialConfig.valid_LP_iff hk'] at hval_orig hval ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd1₀, hd0₀, hd2₀, _⟩ := hval_orig
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, _, _, _, hm0, hm2',
      hp0, hp1, hp2, hp3, hsafe, _⟩ := hval
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hnd_m1 he hd1₀,
      hnd_p1 (hm2 hb.1 (by omega) he) hd0₀, hnd_p1 (hm2 hb.1 (by omega) he) hd2₀,
      hm0, hm2', hp0, hp1, hp2, hp3, hsafe,
      by rwa [hagree _ ((SpecialConfig.hitsCase1_LP_iff hk').mpr
        (Or.inl (by simp [Nat.cast_add])))]⟩
  · rw [SpecialConfig.valid_LP2_iff hk'] at hval_orig hval ⊢
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hd1₀, hd0₀, hd2₀, _⟩ := hval_orig
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, _, _, _, hne3, hc2,
      hp0, hp1, hp2, hp3, hsafe, _⟩ := hval
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hnd_m1 he hd1₀,
      hnd_p1 (hm2 (by omega) (by omega) he) hd0₀, hnd_p1 (hm2 (by omega) (by omega) he) hd2₀,
      hne3, hc2, hp0, hp1, hp2, hp3, hsafe,
      by rwa [hagree _ ((SpecialConfig.hitsCase1_LP2_iff hk').mpr
        (Or.inl (by simp [Nat.cast_add])))]⟩

private lemma dp_other_survives (h : ValidGridState c docs specials) {sp sp' : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    (hm' : sp' ∈ specials) (hne : sp' ≠ sp) {vB vA p₀ : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ q ∈ specials, q.kind = .D → ¬ q.HitsCase1 c vB)
    (hnoDP : sp.kind = .DP2 → ∀ q ∈ specials, q.kind = .DP → ¬ q.HitsCase1 c vB)
    (hvB_hit : sp.HitsCase1 c vB) (hvA_hit : sp.HitsCase1 c vA)
    (hp₀_none : c p₀ = none) (hp₀_hit : sp.HitsCase1 c p₀) {docs₁ : DoctorMap n}
    (hdocs_eq : ∀ v, v ≠ p₀ → docs₁ v = cleanDocs (upd2 c vB vA aB aA) docs v)
    (hdoc_emp : ∀ v : Fin 4 × Fin n,
      (ColEmpty (upd2 c vB vA aB aA) ((v.2 : ℤ) - 1) ∨
        ColEmpty (upd2 c vB vA aB aA) ((v.2 : ℤ) + 1)) → IsDoctor docs₁ v → IsDoctor docs v) :
    sp'.Valid (upd2 c vB vA aB aA) docs₁ := by
  let c₂ := upd2 c vB vA aB aA
  have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  have hvB_ne := (dp_hit_inBlock_and_not_border h hext hm hk hvB_hit).2.1
  have hvA_ne := (dp_hit_inBlock_and_not_border h hext hm hk hvA_hit).2.1
  have hvA_none : c vA = none := by
    have h1 := hA.1; rwa [Function.update_of_ne (vA_ne_vB_of_moves hA)] at h1
  have hD_emp : sp'.kind = .D → ColEmpty c₂ ((sp'.col : ℤ) + 3) := fun hk' r ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3', _, _⟩ :=
      (SpecialConfig.valid_D_iff hk').mp (h.validSpecials hm')
    rw [colAt_eq_of_ne_col (fun h' ↦ hvB_ne (by rwa [← h'])) (fun h' ↦ hvA_ne (by rwa [← h']))]
    exact he3' r
  have hmiss : ∀ (r : Fin 4) (k : Fin n), c (r, k) = none → (c₂ (r, k)).isSome →
      ¬ sp'.HitsCase1 c (r, k) ∧ ¬ (sp'.kind.IsLambda ∧ (k : ℤ) = (sp'.col : ℤ) - 2) := by
    intro r k hc0 hc2
    have hmem : (r, k) = vB ∨ (r, k) = vA := by
      by_contra hnot; push Not at hnot
      have : c₂ (r, k) = c (r, k) := by
        dsimp [c₂, upd2]; rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
      rw [this, hc0] at hc2; simp at hc2
    rcases hmem with h1 | h2
    · rw [h1, show k = vB.2 from congrArg Prod.snd h1]
      by_cases hD : sp'.kind = .D
      · exact ⟨hnoD sp' hm' hD, fun h' ↦ SpecialKind.isLambda_D (hD ▸ h'.1)⟩
      · by_cases hDP : sp.kind = .DP2 ∧ sp'.kind = .DP
        · exact ⟨hnoDP hDP.1 sp' hm' hDP.2, fun h' ↦ SpecialKind.isLambda_DP (hDP.2 ▸ h'.1)⟩
        · exact dp_disjoint_other h hm hk hm' hne hB.1 hvB_hit
    · rw [h2, show k = vA.2 from congrArg Prod.snd h2]
      exact dp_disjoint_other h hm hk hm' hne hvA_none hvA_hit
  have hres := specialConfig_survives_of_disjoint h hc₂ hext (docs₁ := cleanDocs c₂ docs)
    (fun v x hv hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hv⟩)
    (fun v _ hd ↦ isDoctor_cleanDocs_imp hd) hm' hmiss
    (fun hk' _ hne3 _ _ ↦ False.elim (hne3 (hD_emp hk')))
  have hval_clean : sp'.Valid c₂ (cleanDocs c₂ docs) := hres.elim id (·.elim
    (fun h2 ↦ False.elim
      (h2.2.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1 (hD_emp h2.1)))
    (fun ⟨hk', hne3, _⟩ ↦ False.elim (hne3 (hD_emp hk'))))
  exact specialConfig_valid_of_docs_transfer (h.validSpecials hm') hval_clean
    (fun v hv ↦ hdocs_eq v (fun h' ↦
      (dp_disjoint_other h hm hk hm' hne hp₀_none hp₀_hit).1 (h' ▸ hv))) hdoc_emp

lemma dp_finish_step (h : ValidGridState c docs specials) {sp : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    {vB vA : Fin 4 × Fin n} (p₀ : Fin 4 × Fin n) {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ q ∈ specials, q.kind = .D → ¬ q.HitsCase1 c vB)
    (hnoDP : sp.kind = .DP2 → ∀ q ∈ specials, q.kind = .DP → ¬ q.HitsCase1 c vB)
    (hvB_hit : sp.HitsCase1 c vB) (hvA_hit : sp.HitsCase1 c vA)
    (hp₀_none : c p₀ = none) (hp₀_hit : sp.HitsCase1 c p₀)
    {docs₁ : DoctorMap n} (extra : List SpecialConfig)
    (hvd₁ : ValidDoctorMap (upd2 c vB vA aB aA) docs₁)
    (hextra_val : ∀ q ∈ extra, q.Valid (upd2 c vB vA aB aA) docs₁)
    (hdocs_eq : ∀ v, v ≠ p₀ → docs₁ v = cleanDocs (upd2 c vB vA aB aA) docs v)
    (hdoc_emp : ∀ v : Fin 4 × Fin n,
      (ColEmpty (upd2 c vB vA aB aA) ((v.2 : ℤ) - 1) ∨
        ColEmpty (upd2 c vB vA aB aA) ((v.2 : ℤ) + 1)) → IsDoctor docs₁ v → IsDoctor docs v)
    (hp₀_ok : IsSafeVertex (upd2 c vB vA aB aA) p₀ ∨ IsSoundVertex docs₁ p₀ ∨ IsSickVertex extra p₀)
    (hsick_ok : ∀ (r : Fin 4) (k : Fin n), sp.sickCoord = (r, (k : ℤ)) →
      IsSafeVertex (upd2 c vB vA aB aA) (r, k) ∨ IsSoundVertex docs₁ (r, k)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := upd2 c vB vA aB aA
  have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  obtain ⟨hvB_in, _, hvB_nlb, hvB_nrb⟩ := dp_hit_inBlock_and_not_border h hext hm hk hvB_hit
  obtain ⟨hvA_in, _, hvA_nlb, hvA_nrb⟩ := dp_hit_inBlock_and_not_border h hext hm hk hvA_hit
  obtain ⟨hp₀_in, _, hp₀_nlb, hp₀_nrb⟩ := dp_hit_inBlock_and_not_border h hext hm hk hp₀_hit
  refine aliceRestores_of_step h hB hA docs₁ (extra ++ specials.filter fun q ↦ decide (q ≠ sp))
    hvd₁ (fun v hv ↦ by
      by_cases hvp : v = p₀
      · exact hvp ▸ InBlock.mono hext hp₀_in
      · rw [isSoundVertex_iff, hdocs_eq v hvp] at hv
        obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
        exact InBlock.mono hext
          (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun q hqm ↦ by
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hqm
      exact hqm.elim (Or.inl ∘ hextra_val q) fun ⟨hqm', hqne⟩ ↦ Or.inl
        (dp_other_survives h hm hk hqm' hqne hB hA hnoD hnoDP hvB_hit hvA_hit hp₀_none hp₀_hit
          hdocs_eq hdoc_emp))
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂ hext)
      · by_cases hvp : (r, k) = p₀
        · exact hvp ▸ hp₀_ok.imp id (·.imp id fun ⟨q, hqm, hsc⟩ ↦
            ⟨q, List.mem_append_left _ hqm, hsc⟩)
        · exact (isSafeVertex_or_sound_cleanDocs hc₂ hext (Or.inr hsd)).imp id
            (fun hsd' ↦ Or.inl (by rwa [isSoundVertex_iff, hdocs_eq (r, k) hvp]))
      · by_cases hqeq : q = sp
        · exact (hsick_ok r k (hqeq ▸ hsc)).imp id Or.inl
        · exact Or.inr (Or.inr ⟨q, List.mem_append_right _
            (List.mem_filter.mpr ⟨hqm, decide_eq_true hqeq⟩), hsc⟩))
    (fun _ k hmod hnb ↦ False.elim (hnb (hmod.elim (· ▸ hvB_in) (· ▸ hvA_in))))
    (fun r k x _ _ hbr hd hns ↦ by
      rw [hdocs_eq (r, k) (fun h' ↦ hbr.elim (fun hlb ↦ hp₀_nlb (h' ▸ hlb))
        (fun hrb ↦ hp₀_nrb (h' ▸ hrb)))]
      exact (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun r k _ _ hbr hd ↦ hdoc_emp (r, k)
      (hbr.elim (fun hlb ↦ Or.inl hlb.2.2) (fun hrb ↦ Or.inr hrb.2.2.1)) hd)
    (fun _ hmod hrb ↦ False.elim (hmod.elim (hvB_nrb <| · ▸ hrb) (hvA_nrb <| · ▸ hrb)))
    (fun _ hmod hlb ↦ False.elim (hmod.elim (hvB_nlb <| · ▸ hlb) (hvA_nlb <| · ▸ hlb)))
    (fun _ hmod hlb ↦ False.elim (hmod.elim (hvB_nlb <| · ▸ hlb) (hvA_nlb <| · ▸ hlb)))
    (fun _ _ _ _ q hqm hkl hcol ↦ ⟨q, List.mem_append_right _ (List.mem_filter.mpr
      ⟨hqm, decide_eq_true fun h' ↦ by
        rw [h'] at hkl; exact hk.elim (fun h1 ↦ SpecialKind.isLambda_DP (h1 ▸ hkl))
          (fun h1 ↦ SpecialKind.isLambda_DP2 (h1 ▸ hkl))⟩), hkl, hcol⟩)

lemma dp_finish_clean (h : ValidGridState c docs specials) {sp : SpecialConfig}
    (hm : sp ∈ specials) (hk : sp.kind = .DP ∨ sp.kind = .DP2)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ q ∈ specials, q.kind = .D → ¬ q.HitsCase1 c vB)
    (hnoDP : sp.kind = .DP2 → ∀ q ∈ specials, q.kind = .DP → ¬ q.HitsCase1 c vB)
    (hvB_hit : sp.HitsCase1 c vB) (hvA_hit : sp.HitsCase1 c vA)
    (hvd0 : ValidDoctorMap (upd2 c vB vA aB aA) (cleanDocs (upd2 c vB vA aB aA) docs))
    (hsick_ok : ∀ (r : Fin 4) (k : Fin n), sp.sickCoord = (r, (k : ℤ)) →
      IsSafeVertex (upd2 c vB vA aB aA) (r, k) ∨
      IsSoundVertex (cleanDocs (upd2 c vB vA aB aA) docs) (r, k)) :
    AliceRestores (Function.update c vB (some aB)) :=
  dp_finish_step h hm hk vB hB hA hnoD hnoDP hvB_hit hvA_hit hB.1 hvB_hit [] hvd0 (by simp)
    (fun _ _ ↦ rfl) (fun _ _ hd' ↦ isDoctor_cleanDocs_imp hd')
    (Or.inl (isSafeVertex_update_vB hA)) hsick_ok


end Case1DeltaPrimeHelpers

end Papers.arxiv_2412_17668
