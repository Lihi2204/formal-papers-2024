module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, and Juha
   Kontinen, "A New Characterization of $\mathrm{FAC}^{0}$ via Discrete Ordinary Differential
   Equations", lipics-mfcs-2024-10, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2024.10. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».lipics_mfcs_2024_10.CircuitODE2Eval

import «Papers».lipics_mfcs_2024_10.CircuitSimulation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FO-Uniformity and Closure Theorems for `ℓ-ODE₂` and `ℓ-ODE₁` (Propositions 12, 15, 20)

Proves `lengthODE2Fam_isFOUniform` and deduces closure of uniform and non-uniform `FAC⁰`
and `FTC⁰` under `ℓ-ODE₂` and `ℓ-ODE₁`.
-/

public section

namespace Papers.lipics_mfcs_2024_10

open Finset

private theorem ode2u_q_lt {M WK0 L n : ℕ} (hM : M < WK0 + 1) (hL : L < n + 1) :
    M * (n + 1) + L < (WK0 + 1) * (n + 1) := by
  have h1 : (M + 1) * (n + 1) ≤ (WK0 + 1) * (n + 1) := Nat.mul_le_mul_right _ hM
  rw [Nat.add_one_mul] at h1; omega

private theorem ode2u_A_lt {q S1 r WG : ℕ} (hq : q < S1) (hr : r < WG) :
    q * WG + r < S1 * WG := by
  have h1 : (q + 1) * WG ≤ S1 * WG := Nat.mul_le_mul_right _ hq
  rw [Nat.add_one_mul] at h1; omega

private theorem ode2u_H_lt {off idx WH a n : ℕ} (hidx : idx < n) (ha : a < WH) :
    off + idx * WH + a < off + n * WH := by
  have h1 : (idx + 1) * WH ≤ n * WH := Nat.mul_le_mul_right _ hidx
  rw [Nat.add_one_mul] at h1; omega

/-! ### FO-Uniformity of `lengthODE2Fam` -/

theorem lengthODE2Fam_isFOUniform {p : ℕ} (G K : LayeredCircuitFam p)
    (H : LayeredCircuitFam (p + 1))
    (hG : G.IsFOUniform) (hK : K.IsFOUniform) (hH : H.IsFOUniform) :
    (lengthODE2Fam G K H).IsFOUniform := by
  have hGPu : (ode2GP G K H).IsFOUniform := G.padDepth_isFOUniform _ _ hG
  have hKPu : (ode2KP G K H).IsFOUniform := K.padDepth_isFOUniform _ _ hK
  have hKTu : (ode2KT G K H).IsFOUniform := (ode2KP G K H).twinFam_isFOUniform hKPu
  have hHPu : (ode2HP G K H).IsFOUniform := H.padDepth_isFOUniform _ _ hH
  obtain ⟨φGout, hφGout⟩ := hGPu.outLt
  obtain ⟨φGin, hφGin⟩ := hGPu.gate0In
  obtain ⟨φGnot, hφGnot⟩ := hGPu.gate0Not
  obtain ⟨φGct, hφGct⟩ := hGPu.gate0ConstTrue
  obtain ⟨φKout, hφKout⟩ := hKPu.outLt
  obtain ⟨φKTin, hφKTin⟩ := hKTu.gate0In
  obtain ⟨φKTnot, hφKTnot⟩ := hKTu.gate0Not
  obtain ⟨φKTct, hφKTct⟩ := hKTu.gate0ConstTrue
  obtain ⟨φHout, hφHout⟩ := hHPu.outLt
  obtain ⟨φHin, hφHin⟩ := hHPu.gate0In
  obtain ⟨φHnot, hφHnot⟩ := hHPu.gate0Not
  obtain ⟨φHct, hφHct⟩ := hHPu.gate0ConstTrue
  let WGt : ∀ {k}, ArithTerm k := powAdd2Term G.deg
  let WK0t : ∀ {k}, ArithTerm k := powAdd2Term K.deg
  let WKTt : ∀ {k}, ArithTerm k := powAdd2Term (K.deg + 2)
  let WHt : ∀ {k}, ArithTerm k := powAdd2Term H.deg
  let offHt : ∀ {k}, ArithTerm k := .add WGt WKTt
  let offXt : ∀ {k}, ArithTerm k := .add offHt (.mul .nParam WHt)
  let offFt : ∀ {k}, ArithTerm k := .add (.add offXt (.mul (.const 2) .nParam)) (.const 1)
  let offLX1t : ∀ {k}, ArithTerm k := .add (.add (.add WGt WK0t) (.const 1)) .nParam
  let offF1t : ∀ {k}, ArithTerm k := .add (.add offLX1t .nParam) (.const 1)
  let S1t : ∀ {k}, ArithTerm k := .mul (.add WK0t (.const 1)) (.add .nParam (.const 1))
  let h1G : ∀ (n r : ℕ), (r < (n + 2) ^ G.deg ∧ φGout.eval n (fun _ ↦ r) = true) ↔
      r < ((ode2GP G K H).circ n).outWidth := fun n r ↦ by
    constructor
    · rintro ⟨hr, hgo⟩
      have hr' : r < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hr
      rw [hφGout n ⟨r, hr'⟩, decide_eq_true_eq] at hgo; exact hgo
    · intro hro
      have hr' : r < ((ode2GP G K H).circ n).width :=
        lt_of_lt_of_le hro ((ode2GP G K H).circ n).hout_le
      refine ⟨(ode2GP G K H).hwidth n ▸ hr', ?_⟩
      rw [hφGout n ⟨r, hr'⟩, decide_eq_true_eq]; exact hro
  let h1K : ∀ (n m : ℕ), (m < (n + 2) ^ K.deg ∧ φKout.eval n (fun _ ↦ m) = true) ↔
      m < ((ode2KP G K H).circ n).outWidth := fun n m ↦ by
    constructor
    · rintro ⟨hm, hko⟩
      have hm' : m < ((ode2KP G K H).circ n).width := ((ode2KP G K H).hwidth n).symm ▸ hm
      rw [hφKout n ⟨m, hm'⟩, decide_eq_true_eq] at hko; exact hko
    · intro hmo
      have hm' : m < ((ode2KP G K H).circ n).width :=
        lt_of_lt_of_le hmo ((ode2KP G K H).circ n).hout_le
      refine ⟨(ode2KP G K H).hwidth n ▸ hm', ?_⟩
      rw [hφKout n ⟨m, hm'⟩, decide_eq_true_eq]; exact hmo
  let h1H : ∀ (n r : ℕ), (r < (n + 2) ^ H.deg ∧ φHout.eval n (fun _ ↦ r) = true) ↔
      r < ((ode2HP G K H).circ n).outWidth := fun n r ↦ by
    constructor
    · rintro ⟨hr, hho⟩
      have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
      rw [hφHout n ⟨r, hr'⟩, decide_eq_true_eq] at hho; exact hho
    · intro hro
      have hr' : r < ((ode2HP G K H).circ n).width :=
        lt_of_lt_of_le hro ((ode2HP G K H).circ n).hout_le
      refine ⟨(ode2HP G K H).hwidth n ▸ hr', ?_⟩
      rw [hφHout n ⟨r, hr'⟩, decide_eq_true_eq]; exact hro
  refine
    { outLt := ⟨.or (.and (.lt (.var 0) WGt) φGout)
        (.ex WK0t (.and (φKout.relabel (fun _ ↦ 0))
          (.or (.lt (.var 1) (.mul .nParam (.add (.var 0) (.const 1))))
            (.ex WGt (.and (φGout.relabel (fun _ ↦ 0))
              (.eq (.var 2) (.add (.mul .nParam (.add (.var 1) (.const 1))) (.var 0)))))))),
        fun n w ↦ ?_⟩
      gate0In := ⟨.or
        (.and (.lt (.var 0) WGt)
          (.ex (.mul (.const p) .nParam)
            (.and (.eq (.var 2) (.add .nParam (.var 0)))
              (φGin.relabel (Fin.cases 1 (fun _ ↦ 0))))))
        (.or
          (.ex WKTt (.and (.eq (.var 1) (.add WGt (.var 0)))
            (.ex (.mul (.const p) .nParam)
              (.and (.eq (.var 3) (.add .nParam (.var 0)))
                (φKTin.relabel (Fin.cases 1 (fun _ ↦ 0)))))))
          (.or
            (.and (.le .nParam (.var 1))
              (.ex .nParam (.ex WHt
                (.and (.eq (.var 2) (.add (.add offHt (.mul (.var 1) WHt)) (.var 0)))
                  (φHin.relabel (Fin.cases 0 (fun _ ↦ 3)))))))
            (.and (.lt (.var 1) .nParam)
              (.eq (.var 0) (.add offXt (.var 1)))))),
        fun n w pos ↦ ?_⟩
      gate0Not := ⟨.or
        (.and (.lt (.var 0) WGt)
          (.ex (.mul (.const p) .nParam)
            (.and (.eq (.var 2) (.add .nParam (.var 0)))
              (φGnot.relabel (Fin.cases 1 (fun _ ↦ 0))))))
        (.or
          (.ex WKTt (.and (.eq (.var 1) (.add WGt (.var 0)))
            (.ex (.mul (.const p) .nParam)
              (.and (.eq (.var 3) (.add .nParam (.var 0)))
                (φKTnot.relabel (Fin.cases 1 (fun _ ↦ 0)))))))
          (.or
            (.and (.le .nParam (.var 1))
              (.ex .nParam (.ex WHt
                (.and (.eq (.var 2) (.add (.add offHt (.mul (.var 1) WHt)) (.var 0)))
                  (φHnot.relabel (Fin.cases 0 (fun _ ↦ 3)))))))
            (.and (.lt (.var 1) .nParam)
              (.eq (.var 0) (.add (.add offXt .nParam) (.var 1)))))),
        fun n w pos ↦ ?_⟩
      gate0ConstTrue := ⟨.or
        (.and (.lt (.var 0) WGt) φGct)
        (.or
          (.ex WKTt (.and (.eq (.var 1) (.add WGt (.var 0))) (φKTct.relabel (fun _ ↦ 0))))
          (.ex .nParam (.ex WHt
            (.and (.eq (.var 2) (.add (.add offHt (.mul (.var 1) WHt)) (.var 0)))
              (.or (φHct.relabel (fun _ ↦ 0))
                (.ex .nParam (.or
                  (.and (.lt (.var 0) (.var 2)) (φHin.relabel (Fin.cases 1 (fun _ ↦ 0))))
                  (.and (.le (.var 2) (.var 0)) (φHnot.relabel (Fin.cases 1 (fun _ ↦ 0))))))))))),
        fun n w ↦ ?_⟩
      gateLayerIsAnd := fun e ↦ ?_
      gateLayerIsOr := fun e ↦ ?_
      edgeFormula := fun e ↦ ?_ }
  · -- outLt
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, WGt, WK0t, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one]
    have hcomp1 : ∀ (a : ℕ),
        ((Fin.cons a fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ a :=
      fun _ ↦ by funext _; rfl
    have hcomp2 : ∀ (r m : ℕ),
        (Fin.cons r (Fin.cons m fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) = fun _ ↦ r :=
      fun _ _ ↦ by funext _; rfl
    have hv2 : ∀ (r m : ℕ),
        @Fin.cons 2 (fun _ ↦ ℕ) r (@Fin.cons 1 (fun _ ↦ ℕ) m fun _ ↦ w) 2 = w := fun _ _ ↦ rfl
    simp only [hcomp1, hcomp2, hv2]
    change _ ↔ w < n * ((ode2KP G K H).circ n).outWidth + ((ode2GP G K H).circ n).outWidth
    constructor
    · rintro (hg | ⟨m, hmW, hko, hlt | ⟨r, hrW, hgo, heq⟩⟩)
      · have hro := (h1G n w).mp hg; omega
      · have hmo := (h1K n m).mp ⟨hmW, hko⟩
        have : n * (m + 1) ≤ n * ((ode2KP G K H).circ n).outWidth :=
          Nat.mul_le_mul_left n (by omega)
        omega
      · have hmo := (h1K n m).mp ⟨hmW, hko⟩
        have hro := (h1G n r).mp ⟨hrW, hgo⟩
        have : n * (m + 1) ≤ n * ((ode2KP G K H).circ n).outWidth :=
          Nat.mul_le_mul_left n (by omega)
        omega
    · intro hlt
      by_cases hk0 : ((ode2KP G K H).circ n).outWidth = 0
      · rw [hk0, mul_zero, zero_add] at hlt
        exact Or.inl ((h1G n w).mpr hlt)
      · let m := ((ode2KP G K H).circ n).outWidth - 1
        have hmo : m < ((ode2KP G K H).circ n).outWidth := by omega
        have hm1 : m + 1 = ((ode2KP G K H).circ n).outWidth := by omega
        obtain ⟨hmW, hko⟩ := (h1K n m).mpr hmo
        right; refine ⟨m, hmW, hko, ?_⟩
        by_cases h1 : w < n * (m + 1)
        · exact Or.inl h1
        · right
          let r := w - n * (m + 1)
          have hro : r < ((ode2GP G K H).circ n).outWidth := by rw [← hm1] at hlt; omega
          obtain ⟨hrW, hgo⟩ := (h1G n r).mpr hro
          exact ⟨r, hrW, hgo, by omega⟩
  · -- gate0In
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, hpos⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, offXt, eval_powAdd2Term,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcG : ∀ p' : ℕ,
        (Fin.cons p' ![w, pos] ∘ Fin.cases (1 : Fin 3) fun _ ↦ (0 : Fin 3)) = ![w, p'] :=
      fun _ ↦ by funext k; fin_cases k <;> rfl
    have hcK : ∀ p' r : ℕ,
        (@Fin.cons 3 (fun _ ↦ ℕ) p' (@Fin.cons 2 (fun _ ↦ ℕ) r ![w, pos]) ∘
          Fin.cases (1 : Fin 4) fun _ ↦ (0 : Fin 4)) = ![r, p'] :=
      fun _ _ ↦ by funext k; fin_cases k <;> rfl
    have hcH : ∀ r u : ℕ,
        (@Fin.cons 3 (fun _ ↦ ℕ) r (@Fin.cons 2 (fun _ ↦ ℕ) u ![w, pos]) ∘
          Fin.cases (0 : Fin 4) fun _ ↦ (3 : Fin 4)) = ![r, pos] :=
      fun _ _ ↦ by funext k; fin_cases k <;> rfl
    have hv2_3 : ∀ a : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) a ![w, pos] 2 = pos := fun _ ↦ rfl
    have hv3_4 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![w, pos]) 3 =
        pos := fun _ _ ↦ rfl
    have hv2_4 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![w, pos]) 2 =
        w := fun _ _ ↦ rfl
    simp only [hcG, hcK, hcH, hv2_3, hv3_4, hv2_4]
    change _ ↔ ode2Gate0 G K H n w = .input pos
    constructor
    · rintro (⟨hwG, p', hp', hpeq, hin⟩ | ⟨r, hr, hweq, p', hp', hpeq, hin⟩ |
        ⟨hge, u, hu, r, hr, hweq, hin⟩ | ⟨hlt, hweq⟩)
      · have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
        rw [hφGin n ⟨w, hw'⟩ ⟨p', hp'⟩, decide_eq_true_eq] at hin
        dsimp only [ode2Gate0]; simp only [hwG, ↓reduceDIte, hin, hpeq]
      · have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
        rw [hφKTin n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq] at hin
        have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
        have hsub : w - (n + 2) ^ G.deg = r := by omega
        dsimp only [ode2Gate0]; simp only [h1, h2, ↓reduceDIte, hsub, hin, hpeq]
      · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
        rw [hφHin n ⟨r, hr'⟩ ⟨pos, hpos⟩, decide_eq_true_eq] at hin
        rw [hweq, ode2Gate0_H G K H n u r hu hr, hin]
        have hnot : ¬(pos < n) := by omega
        simp [hnot]
      · dsimp only [ode2Gate0]
        have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
        have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by omega
        have h4 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by omega
        have hsub : w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) = pos := by
          omega
        simp only [h1, h2, h3, ↓reduceDIte, h4, ↓reduceIte, hsub]
    · intro h
      dsimp only [ode2Gate0] at h
      by_cases hwG : w < (n + 2) ^ G.deg
      · simp only [hwG, ↓reduceDIte] at h
        rcases (ode2GP G K H |>.circ n).hgate0 ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩ with
            ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
        · injection h with hpeq
          left; refine ⟨hwG, p', hp', hpeq.symm, ?_⟩
          rw [hφGin n ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩ ⟨p', hp'⟩, decide_eq_true_eq]
          exact hg
        · cases h
        · cases h
      · simp only [hwG, ↓reduceDIte] at h
        by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
        · simp only [hwK, ↓reduceDIte] at h
          let r := w - (n + 2) ^ G.deg
          have hr : r < (n + 2) ^ (K.deg + 2) := by omega
          have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
          rcases (ode2KT G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
              ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
          · injection h with hpeq
            right; left; refine ⟨r, hr, by omega, p', hp', hpeq.symm, ?_⟩
            rw [hφKTin n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
          · cases h
          · cases h
        · simp only [hwK, ↓reduceDIte] at h
          by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
          · simp only [hwH, ↓reduceDIte] at h
            have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
            let u := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
            let r := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
            have hu : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
            have hr : r < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
            have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
            have hweq : w = (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r := by
              have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                ((n + 2) ^ H.deg)
              rw [mul_comm] at this; dsimp [u, r]; omega
            rcases (ode2HP G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
                ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
            · dsimp only at h
              by_cases hlt : p' < n
              · simp only [hlt, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; injection h with hpeq; subst hpeq
                right; right; left; refine ⟨by omega, u, hu, r, hr, hweq, ?_⟩
                rw [hφHin n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
            · dsimp only at h; split_ifs at h
            · cases h
          · simp only [hwH, ↓reduceDIte] at h
            split_ifs at h with h4 h5
            · injection h with hpeq
              right; right; right; exact ⟨by omega, by omega⟩
  · -- gate0Not
    rcases w with ⟨w, _⟩; rcases pos with ⟨pos, hpos⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, offXt, eval_powAdd2Term,
      Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcG : ∀ p' : ℕ,
        (Fin.cons p' ![w, pos] ∘ Fin.cases (1 : Fin 3) fun _ ↦ (0 : Fin 3)) = ![w, p'] :=
      fun _ ↦ by funext k; fin_cases k <;> rfl
    have hcK : ∀ p' r : ℕ,
        (@Fin.cons 3 (fun _ ↦ ℕ) p' (@Fin.cons 2 (fun _ ↦ ℕ) r ![w, pos]) ∘
          Fin.cases (1 : Fin 4) fun _ ↦ (0 : Fin 4)) = ![r, p'] :=
      fun _ _ ↦ by funext k; fin_cases k <;> rfl
    have hcH : ∀ r u : ℕ,
        (@Fin.cons 3 (fun _ ↦ ℕ) r (@Fin.cons 2 (fun _ ↦ ℕ) u ![w, pos]) ∘
          Fin.cases (0 : Fin 4) fun _ ↦ (3 : Fin 4)) = ![r, pos] :=
      fun _ _ ↦ by funext k; fin_cases k <;> rfl
    have hv2_3 : ∀ a : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) a ![w, pos] 2 = pos := fun _ ↦ rfl
    have hv3_4 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![w, pos]) 3 =
        pos := fun _ _ ↦ rfl
    have hv2_4 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![w, pos]) 2 =
        w := fun _ _ ↦ rfl
    simp only [hcG, hcK, hcH, hv2_3, hv3_4, hv2_4]
    change _ ↔ ode2Gate0 G K H n w = .not pos
    constructor
    · rintro (⟨hwG, p', hp', hpeq, hnt⟩ | ⟨r, hr, hweq, p', hp', hpeq, hnt⟩ |
        ⟨hge, u, hu, r, hr, hweq, hnt⟩ | ⟨hlt, hweq⟩)
      · have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
        rw [hφGnot n ⟨w, hw'⟩ ⟨p', hp'⟩, decide_eq_true_eq] at hnt
        dsimp only [ode2Gate0]; simp only [hwG, ↓reduceDIte, hnt, hpeq]
      · have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
        rw [hφKTnot n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq] at hnt
        have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
        have hsub : w - (n + 2) ^ G.deg = r := by omega
        dsimp only [ode2Gate0]; simp only [h1, h2, ↓reduceDIte, hsub, hnt, hpeq]
      · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
        rw [hφHnot n ⟨r, hr'⟩ ⟨pos, hpos⟩, decide_eq_true_eq] at hnt
        rw [hweq, ode2Gate0_H G K H n u r hu hr, hnt]
        have hnot : ¬(pos < n) := by omega
        simp [hnot]
      · dsimp only [ode2Gate0]
        have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
        have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by omega
        have h4 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by
          omega
        have h5 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + 2 * n := by
          omega
        have hsub : w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) =
            pos := by omega
        simp only [h1, h2, h3, ↓reduceDIte, h4, h5, ↓reduceIte, hsub]
    · intro h
      dsimp only [ode2Gate0] at h
      by_cases hwG : w < (n + 2) ^ G.deg
      · simp only [hwG, ↓reduceDIte] at h
        rcases (ode2GP G K H |>.circ n).hgate0 ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩ with
            ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
        · cases h
        · injection h with hpeq
          left; refine ⟨hwG, p', hp', hpeq.symm, ?_⟩
          rw [hφGnot n ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩ ⟨p', hp'⟩, decide_eq_true_eq]
          exact hg
        · cases h
      · simp only [hwG, ↓reduceDIte] at h
        by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
        · simp only [hwK, ↓reduceDIte] at h
          let r := w - (n + 2) ^ G.deg
          have hr : r < (n + 2) ^ (K.deg + 2) := by omega
          have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
          rcases (ode2KT G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
              ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
          · cases h
          · injection h with hpeq
            right; left; refine ⟨r, hr, by omega, p', hp', hpeq.symm, ?_⟩
            rw [hφKTnot n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
          · cases h
        · simp only [hwK, ↓reduceDIte] at h
          by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
          · simp only [hwH, ↓reduceDIte] at h
            have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
            let u := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
            let r := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
            have hu : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
            have hr : r < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
            have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
            have hweq : w = (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r := by
              have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                ((n + 2) ^ H.deg)
              rw [mul_comm] at this; dsimp [u, r]; omega
            rcases (ode2HP G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
                ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
            · dsimp only at h; split_ifs at h
            · dsimp only at h
              by_cases hlt : p' < n
              · simp only [hlt, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h; injection h with hpeq; subst hpeq
                right; right; left; refine ⟨by omega, u, hu, r, hr, hweq, ?_⟩
                rw [hφHnot n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
            · cases h
          · simp only [hwH, ↓reduceDIte] at h
            split_ifs at h with h4 h5
            · injection h with hpeq
              right; right; right; exact ⟨by omega, by omega⟩
  · -- gate0ConstTrue
    rcases w with ⟨w, _⟩
    rw [Bool.eq_iff_iff]
    simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
      ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one]
    have hcK1 : ∀ r : ℕ,
        ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r :=
      fun _ ↦ by funext _; rfl
    have hcH1 : ∀ r u : ℕ,
        ((Fin.cons r (Fin.cons u fun _ : Fin 1 ↦ w)) ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) = fun _ ↦ r :=
      fun _ _ ↦ by funext _; rfl
    have hcH2 : ∀ pos r u : ℕ,
        (@Fin.cons 3 (fun _ ↦ ℕ) pos (@Fin.cons 2 (fun _ ↦ ℕ) r (Fin.cons u fun _ : Fin 1 ↦ w)) ∘
          Fin.cases (1 : Fin 4) fun _ ↦ (0 : Fin 4)) = ![r, pos] :=
      fun _ _ _ ↦ by funext k; fin_cases k <;> rfl
    have hv2_3 : ∀ r u : ℕ,
        @Fin.cons 2 (fun _ ↦ ℕ) r (@Fin.cons 1 (fun _ ↦ ℕ) u fun _ ↦ w) 2 = w := fun _ _ ↦ rfl
    have hv2_4 : ∀ pos r u : ℕ,
        @Fin.cons 3 (fun _ ↦ ℕ) pos (@Fin.cons 2 (fun _ ↦ ℕ) r (Fin.cons u fun _ : Fin 1 ↦ w)) 2 =
          u := fun _ _ _ ↦ rfl
    simp only [hcK1, hcH1, hcH2, hv2_3, hv2_4]
    change _ ↔ ode2Gate0 G K H n w = .const true
    constructor
    · rintro (⟨hwG, hct⟩ | ⟨r, hr, hweq, hct⟩ | ⟨u, hu, r, hr, hweq, hct | ⟨pos, hpos, hcase⟩⟩)
      · have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
        rw [hφGct n ⟨w, hw'⟩, decide_eq_true_eq] at hct
        dsimp only [ode2Gate0]; simp only [hwG, ↓reduceDIte, hct]
      · have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
        rw [hφKTct n ⟨r, hr'⟩, decide_eq_true_eq] at hct
        have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
        have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
        have hsub : w - (n + 2) ^ G.deg = r := by omega
        dsimp only [ode2Gate0]; simp only [h1, h2, ↓reduceDIte, hsub, hct]
      · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
        rw [hφHct n ⟨r, hr'⟩, decide_eq_true_eq] at hct
        rw [hweq, ode2Gate0_H G K H n u r hu hr, hct]
      · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
        have hp' : pos < (p + 1) * n := by nlinarith
        rw [hweq, ode2Gate0_H G K H n u r hu hr]
        rcases hcase with ⟨hpu, hin⟩ | ⟨hup, hnt⟩
        · rw [hφHin n ⟨r, hr'⟩ ⟨pos, hp'⟩, decide_eq_true_eq] at hin
          simp only [hin, hpos, ↓reduceIte, hpu, decide_true]
        · rw [hφHnot n ⟨r, hr'⟩ ⟨pos, hp'⟩, decide_eq_true_eq] at hnt
          simp only [hnt, hpos, ↓reduceIte, hup, decide_true]
    · intro h
      dsimp only [ode2Gate0] at h
      by_cases hwG : w < (n + 2) ^ G.deg
      · simp only [hwG, ↓reduceDIte] at h
        rcases (ode2GP G K H |>.circ n).hgate0 ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩ with
            ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
        · cases h
        · cases h
        · injection h with hv; subst hv
          left; refine ⟨hwG, ?_⟩
          rw [hφGct n ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩, decide_eq_true_eq]; exact hg
      · simp only [hwG, ↓reduceDIte] at h
        by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
        · simp only [hwK, ↓reduceDIte] at h
          let r := w - (n + 2) ^ G.deg
          have hr : r < (n + 2) ^ (K.deg + 2) := by omega
          have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
          rcases (ode2KT G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
              ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
          · cases h
          · cases h
          · injection h with hv; subst hv
            right; left; refine ⟨r, hr, by omega, ?_⟩
            rw [hφKTct n ⟨r, hr'⟩, decide_eq_true_eq]; exact hg
        · simp only [hwK, ↓reduceDIte] at h
          by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
          · simp only [hwH, ↓reduceDIte] at h
            have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
            let u := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
            let r := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
            have hu : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
            have hr : r < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
            have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
            have hweq : w = (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + u * (n + 2) ^ H.deg + r := by
              have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                ((n + 2) ^ H.deg)
              rw [mul_comm] at this; dsimp [u, r]; omega
            right; right; refine ⟨u, hu, r, hr, hweq, ?_⟩
            rcases (ode2HP G K H |>.circ n).hgate0 ⟨r, hr'⟩ with
                ⟨p', hp', hg | hg⟩ | ⟨val, hg⟩ <;> rw [hg] at h
            · dsimp only at h
              by_cases hlt : p' < n
              · simp only [hlt, ↓reduceIte] at h
                injection h with hdec; rw [decide_eq_true_eq] at hdec
                right; refine ⟨p', hlt, Or.inl ⟨hdec, ?_⟩⟩
                rw [hφHin n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
              · simp only [hlt, ↓reduceIte] at h; cases h
            · dsimp only at h
              by_cases hlt : p' < n
              · simp only [hlt, ↓reduceIte] at h
                injection h with hdec; rw [decide_eq_true_eq] at hdec
                right; refine ⟨p', hlt, Or.inr ⟨hdec, ?_⟩⟩
                rw [hφHnot n ⟨r, hr'⟩ ⟨p', hp'⟩, decide_eq_true_eq]; exact hg
              · simp only [hlt, ↓reduceIte] at h; cases h
            · injection h with hv; subst hv
              left; rw [hφHct n ⟨r, hr'⟩, decide_eq_true_eq]; exact hg
          · simp only [hwH, ↓reduceDIte] at h
            split_ifs at h; cases h
  · -- gateLayerIsAnd
    by_cases he : e.1 < ode2Depth G K H
    · obtain ⟨φGa, hφGa⟩ := hGPu.gateLayerIsAnd ⟨e.1, he⟩
      obtain ⟨φKa, hφKa⟩ := hKTu.gateLayerIsAnd ⟨e.1, he⟩
      obtain ⟨φHa, hφHa⟩ := hHPu.gateLayerIsAnd ⟨e.1, he⟩
      let xPart : ArithFormula 1 :=
        if e.1 = 0 then .and (.le offXt (.var 0)) (.le (.var 0) (.add offXt .nParam)) else .falsum
      refine ⟨.or (.and (.lt (.var 0) WGt) φGa)
        (.or (.ex WKTt (.and (.eq (.var 1) (.add WGt (.var 0))) (φKa.relabel (fun _ ↦ 0))))
          (.or (.ex .nParam (.ex WHt
            (.and (.eq (.var 2) (.add (.add offHt (.mul (.var 1) WHt)) (.var 0)))
              (φHa.relabel (fun _ ↦ 0)))))
            xPart)), fun n w ↦ ?_⟩
      rcases w with ⟨w, _⟩
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
        ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, eval_powAdd2Term,
        Fin.cons_zero, Fin.cons_one]
      have hcK1 : ∀ r : ℕ,
          ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r :=
        fun _ ↦ by funext _; rfl
      have hcH1 : ∀ r u : ℕ,
          ((Fin.cons r (Fin.cons u fun _ : Fin 1 ↦ w)) ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) =
            fun _ ↦ r := fun _ _ ↦ by funext _; rfl
      have hv2_3 : ∀ r u : ℕ,
          @Fin.cons 2 (fun _ ↦ ℕ) r (@Fin.cons 1 (fun _ ↦ ℕ) u fun _ ↦ w) 2 = w := fun _ _ ↦ rfl
      simp only [hcK1, hcH1, hv2_3]
      change _ ↔ ode2GateLayer G K H n e.1 w = .and
      constructor
      · rintro (⟨hwG, ha⟩ | ⟨r, hr, hweq, ha⟩ | ⟨u, hu, r, hr, hweq, ha⟩ | hx)
        · have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
          rw [hφGa n ⟨w, hw'⟩, decide_eq_true_eq] at ha
          dsimp only [ode2GateLayer]; simp only [he, hwG, ↓reduceDIte, ha]
        · have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
          rw [hφKa n ⟨r, hr'⟩, decide_eq_true_eq] at ha
          have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
          have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
          have hsub : w - (n + 2) ^ G.deg = r := by omega
          dsimp only [ode2GateLayer]; simp only [he, h1, h2, ↓reduceDIte, hsub, ha]
        · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
          rw [hφHa n ⟨r, hr'⟩, decide_eq_true_eq] at ha
          rw [hweq, ode2GateLayer_H G K H n e.1 u r he hu hr]; exact ha
        · dsimp only [xPart] at hx
          by_cases he0 : e.1 = 0
          · simp only [he0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and, Bool.and_eq_true,
              decide_eq_true_eq, ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt,
              eval_powAdd2Term] at hx
            have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
              omega
            have hc : e.1 = 0 ∧ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n :=
              ⟨he0, hx.1, hx.2⟩
            dsimp only [ode2GateLayer]
            simp only [he, h1, h2, h3, ↓reduceDIte]
            simp only [hc, true_and, ↓reduceIte]
          · simp only [he0, ↓reduceIte, ArithFormula.eval, Bool.false_eq_true] at hx
      · intro h
        dsimp only [ode2GateLayer] at h; simp only [he, ↓reduceDIte] at h
        by_cases hwG : w < (n + 2) ^ G.deg
        · simp only [hwG, ↓reduceDIte] at h
          left; refine ⟨hwG, ?_⟩
          rw [hφGa n ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩, decide_eq_true_eq]; exact h
        · simp only [hwG, ↓reduceDIte] at h
          by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
          · simp only [hwK, ↓reduceDIte] at h
            let r := w - (n + 2) ^ G.deg
            have hr : r < (n + 2) ^ (K.deg + 2) := by omega
            right; left; refine ⟨r, hr, by omega, ?_⟩
            rw [hφKa n ⟨r, ((ode2KT G K H).hwidth n).symm ▸ hr⟩, decide_eq_true_eq]; exact h
          · simp only [hwK, ↓reduceDIte] at h
            by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
            · simp only [hwH, ↓reduceDIte] at h
              have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
              let u := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
              let r := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
              have hu : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
              have hr : r < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
              have hweq : w = (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) +
                  u * (n + 2) ^ H.deg + r := by
                have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                  ((n + 2) ^ H.deg)
                rw [mul_comm] at this; dsimp [u, r]; omega
              right; right; left; refine ⟨u, hu, r, hr, hweq, ?_⟩
              rw [hφHa n ⟨r, ((ode2HP G K H).hwidth n).symm ▸ hr⟩, decide_eq_true_eq]; exact h
            · simp only [hwH, ↓reduceDIte] at h
              split_ifs at h with hc
              right; right; right
              dsimp only [xPart]
              simp only [hc.1, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                Bool.and_eq_true, decide_eq_true_eq, ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt,
                eval_powAdd2Term]
              exact ⟨hc.2.1, hc.2.2⟩
    · by_cases heD : e.1 = ode2Depth G K H ∨ e.1 = ode2Depth G K H + 1
      · refine ⟨.verum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .verum = decide (ode2GateLayer G K H n e.1 w = .and)
        dsimp only [ode2GateLayer, ArithFormula.verum, ArithFormula.eval]
        simp only [he, ↓reduceDIte]
        rcases heD with h | h
        · simp only [h, ↓reduceIte, decide_true]; rfl
        · have hne : ¬(e.1 = ode2Depth G K H) := by omega
          simp only [hne, ↓reduceIte]; simp only [h, ↓reduceIte, decide_true]; rfl
      · refine ⟨.falsum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .falsum = decide (ode2GateLayer G K H n e.1 w = .and)
        dsimp only [ode2GateLayer, ArithFormula.eval]
        have h1 : ¬(e.1 = ode2Depth G K H) := fun h ↦ heD (Or.inl h)
        have h2 : ¬(e.1 = ode2Depth G K H + 1) := fun h ↦ heD (Or.inr h)
        simp only [he, ↓reduceDIte, h1, h2, ↓reduceIte]
        symm; simp only [decide_eq_false_iff_not]; intro h; cases h
  · -- gateLayerIsOr
    by_cases he : e.1 < ode2Depth G K H
    · obtain ⟨φGo, hφGo⟩ := hGPu.gateLayerIsOr ⟨e.1, he⟩
      obtain ⟨φKo, hφKo⟩ := hKTu.gateLayerIsOr ⟨e.1, he⟩
      obtain ⟨φHo, hφHo⟩ := hHPu.gateLayerIsOr ⟨e.1, he⟩
      let xPart : ArithFormula 1 :=
        if e.1 = 0 then .lt (.add offXt .nParam) (.var 0) else .le offXt (.var 0)
      refine ⟨.or (.and (.lt (.var 0) WGt) φGo)
        (.or (.ex WKTt (.and (.eq (.var 1) (.add WGt (.var 0))) (φKo.relabel (fun _ ↦ 0))))
          (.or (.ex .nParam (.ex WHt
            (.and (.eq (.var 2) (.add (.add offHt (.mul (.var 1) WHt)) (.var 0)))
              (φHo.relabel (fun _ ↦ 0)))))
            xPart)), fun n w ↦ ?_⟩
      rcases w with ⟨w, _⟩
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
        ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, eval_powAdd2Term,
        Fin.cons_zero, Fin.cons_one]
      have hcK1 : ∀ r : ℕ,
          ((Fin.cons r fun _ : Fin 1 ↦ w) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) = fun _ ↦ r :=
        fun _ ↦ by funext _; rfl
      have hcH1 : ∀ r u : ℕ,
          ((Fin.cons r (Fin.cons u fun _ : Fin 1 ↦ w)) ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) =
            fun _ ↦ r := fun _ _ ↦ by funext _; rfl
      have hv2_3 : ∀ r u : ℕ,
          @Fin.cons 2 (fun _ ↦ ℕ) r (@Fin.cons 1 (fun _ ↦ ℕ) u fun _ ↦ w) 2 = w := fun _ _ ↦ rfl
      simp only [hcK1, hcH1, hv2_3]
      change _ ↔ ode2GateLayer G K H n e.1 w = .or
      constructor
      · rintro (⟨hwG, ho⟩ | ⟨r, hr, hweq, ho⟩ | ⟨u, hu, r, hr, hweq, ho⟩ | hx)
        · have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
          rw [hφGo n ⟨w, hw'⟩, decide_eq_true_eq] at ho
          dsimp only [ode2GateLayer]; simp only [he, hwG, ↓reduceDIte, ho]
        · have hr' : r < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hr
          rw [hφKo n ⟨r, hr'⟩, decide_eq_true_eq] at ho
          have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
          have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
          have hsub : w - (n + 2) ^ G.deg = r := by omega
          dsimp only [ode2GateLayer]; simp only [he, h1, h2, ↓reduceDIte, hsub, ho]
        · have hr' : r < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hr
          rw [hφHo n ⟨r, hr'⟩, decide_eq_true_eq] at ho
          rw [hweq, ode2GateLayer_H G K H n e.1 u r he hu hr]; exact ho
        · dsimp only [xPart] at hx
          by_cases he0 : e.1 = 0
          · simp only [he0, ↓reduceIte, ArithFormula.eval_lt, decide_eq_true_eq,
              ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term] at hx
            have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
              omega
            have hnot : ¬(e.1 = 0 ∧ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤
                w ∧ w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by
              omega
            dsimp only [ode2GateLayer]; simp only [he, h1, h2, h3, ↓reduceDIte, hnot, ↓reduceIte]
          · simp only [he0, ↓reduceIte, ArithFormula.eval, decide_eq_true_eq,
              ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term] at hx
            have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
              omega
            have hnot : ¬(e.1 = 0 ∧ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤
                w ∧ w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by
              omega
            dsimp only [ode2GateLayer]; simp only [he, h1, h2, h3, ↓reduceDIte, hnot, ↓reduceIte]
      · intro h
        dsimp only [ode2GateLayer] at h; simp only [he, ↓reduceDIte] at h
        by_cases hwG : w < (n + 2) ^ G.deg
        · simp only [hwG, ↓reduceDIte] at h
          left; refine ⟨hwG, ?_⟩
          rw [hφGo n ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩, decide_eq_true_eq]; exact h
        · simp only [hwG, ↓reduceDIte] at h
          by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
          · simp only [hwK, ↓reduceDIte] at h
            let r := w - (n + 2) ^ G.deg
            have hr : r < (n + 2) ^ (K.deg + 2) := by omega
            right; left; refine ⟨r, hr, by omega, ?_⟩
            rw [hφKo n ⟨r, ((ode2KT G K H).hwidth n).symm ▸ hr⟩, decide_eq_true_eq]; exact h
          · simp only [hwK, ↓reduceDIte] at h
            by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
            · simp only [hwH, ↓reduceDIte] at h
              have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
              let u := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
              let r := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
              have hu : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
              have hr : r < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
              have hweq : w = (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) +
                  u * (n + 2) ^ H.deg + r := by
                have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                  ((n + 2) ^ H.deg)
                rw [mul_comm] at this; dsimp [u, r]; omega
              right; right; left; refine ⟨u, hu, r, hr, hweq, ?_⟩
              rw [hφHo n ⟨r, ((ode2HP G K H).hwidth n).symm ▸ hr⟩, decide_eq_true_eq]; exact h
            · simp only [hwH, ↓reduceDIte] at h
              split_ifs at h with hc
              right; right; right
              dsimp only [xPart]
              by_cases he0 : e.1 = 0
              · simp only [he0, ↓reduceIte, ArithFormula.eval_lt, decide_eq_true_eq,
                  ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term]; omega
              · simp only [he0, ↓reduceIte, ArithFormula.eval, decide_eq_true_eq,
                  ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term]; omega
    · by_cases heD : e.1 = ode2Depth G K H ∨ e.1 = ode2Depth G K H + 1
      · refine ⟨.falsum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .falsum = decide (ode2GateLayer G K H n e.1 w = .or)
        dsimp only [ode2GateLayer, ArithFormula.eval]
        simp only [he, ↓reduceDIte]
        rcases heD with h | h
        · simp only [h, ↓reduceIte]
          symm; simp only [decide_eq_false_iff_not]; intro hc; cases hc
        · have hne : ¬(e.1 = ode2Depth G K H) := by omega
          simp only [hne, ↓reduceIte]; simp only [h, ↓reduceIte]
          symm; simp only [decide_eq_false_iff_not]; intro hc; cases hc
      · refine ⟨.verum, fun n w ↦ ?_⟩
        rcases w with ⟨w, _⟩
        change ArithFormula.eval n _ .verum = decide (ode2GateLayer G K H n e.1 w = .or)
        dsimp only [ode2GateLayer, ArithFormula.verum, ArithFormula.eval]
        have h1 : ¬(e.1 = ode2Depth G K H) := fun h ↦ heD (Or.inl h)
        have h2 : ¬(e.1 = ode2Depth G K H + 1) := fun h ↦ heD (Or.inr h)
        simp only [he, ↓reduceDIte, h1, h2, ↓reduceIte, decide_true]; rfl
  · -- edgeFormula
    by_cases he : e.1 < ode2Depth G K H
    · obtain ⟨φGe, hφGe⟩ := hGPu.edgeFormula ⟨e.1, he⟩
      obtain ⟨φKe, hφKe⟩ := hKTu.edgeFormula ⟨e.1, he⟩
      obtain ⟨φHe, hφHe⟩ := hHPu.edgeFormula ⟨e.1, he⟩
      let xEdge : ArithFormula 2 :=
        if e.1 = 0 then
          .or
            (.and (.eq (.var 1) offXt)
              (.and (.le (.add offXt .nParam) (.var 0))
                (.lt (.var 0) (.add offXt (.mul (.const 2) .nParam)))))
            (.ex .nParam
              (.and (.eq (.var 2) (.add (.add offXt (.var 0)) (.const 1)))
                (.or (.eq (.var 1) (.add offXt (.var 0)))
                  (.and (.le (.add (.add offXt .nParam) (.add (.var 0) (.const 1))) (.var 1))
                    (.lt (.var 1) (.add offXt (.mul (.const 2) .nParam)))))))
        else
          .and (.le offXt (.var 1))
            (.and (.le (.var 1) (.add offXt .nParam)) (.eq (.var 0) (.var 1)))
      refine ⟨.or
        (.and (.lt (.var 0) WGt) (.and (.lt (.var 1) WGt) φGe))
        (.or
          (.ex WKTt (.ex WKTt
            (.and (.eq (.var 2) (.add WGt (.var 0)))
              (.and (.eq (.var 3) (.add WGt (.var 1)))
                (φKe.relabel (Fin.cases 0 (fun _ ↦ 1)))))))
          (.or
            (.ex .nParam (.ex WHt (.ex WHt
              (.and (.eq (.var 3) (.add (.add offHt (.mul (.var 2) WHt)) (.var 0)))
                (.and (.eq (.var 4) (.add (.add offHt (.mul (.var 2) WHt)) (.var 1)))
                  (φHe.relabel (Fin.cases 0 (fun _ ↦ 1))))))))
            xEdge)), fun n u w ↦ ?_⟩
      rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
      rw [Bool.eq_iff_iff]
      simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
        ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [ArithTerm.eval, WGt, WKTt, WHt, offHt, eval_powAdd2Term,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hK2 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u, w]) 2 = u :=
        fun _ _ ↦ rfl
      have hK3 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u, w]) 3 = w :=
        fun _ _ ↦ rfl
      have hcK : ∀ a b : ℕ,
          (Fin.cons a (Fin.cons b ![u, w]) ∘ Fin.cases (0 : Fin 4) fun _ ↦ (1 : Fin 4)) = ![a, b] :=
        fun _ _ ↦ by funext k; fin_cases k <;> rfl
      have hH2 : ∀ a b idx : ℕ,
          @Fin.cons 4 (fun _ ↦ ℕ) a (@Fin.cons 3 (fun _ ↦ ℕ) b
            (@Fin.cons 2 (fun _ ↦ ℕ) idx ![u, w])) 2 = idx := fun _ _ _ ↦ rfl
      have hH3 : ∀ a b idx : ℕ,
          @Fin.cons 4 (fun _ ↦ ℕ) a (@Fin.cons 3 (fun _ ↦ ℕ) b
            (@Fin.cons 2 (fun _ ↦ ℕ) idx ![u, w])) 3 = u := fun _ _ _ ↦ rfl
      have hH4 : ∀ a b idx : ℕ,
          @Fin.cons 4 (fun _ ↦ ℕ) a (@Fin.cons 3 (fun _ ↦ ℕ) b
            (@Fin.cons 2 (fun _ ↦ ℕ) idx ![u, w])) 4 = w := fun _ _ _ ↦ rfl
      have hcH : ∀ a b idx : ℕ,
          (Fin.cons a (Fin.cons b (Fin.cons idx ![u, w])) ∘
            Fin.cases (0 : Fin 5) fun _ ↦ (1 : Fin 5)) = ![a, b] :=
        fun _ _ _ ↦ by funext k; fin_cases k <;> rfl
      simp only [hK2, hK3, hcK, hH2, hH3, hH4, hcH]
      change _ ↔ ode2Edge G K H n e.1 u w = true
      constructor
      · rintro (⟨huG, hwG, hed⟩ | ⟨b, hb, a, ha, hueq, hweq, hed⟩ |
          ⟨idx, hidx, b, hb, a, ha, hueq, hweq, hed⟩ | hx)
        · have hu' : u < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ huG
          have hw' : w < ((ode2GP G K H).circ n).width := ((ode2GP G K H).hwidth n).symm ▸ hwG
          rw [hφGe n ⟨u, hu'⟩ ⟨w, hw'⟩] at hed
          dsimp only [ode2Edge]; simp only [he, hwG, huG, ↓reduceDIte, hed]
        · have ha' : a < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ ha
          have hb' : b < ((ode2KT G K H).circ n).width := ((ode2KT G K H).hwidth n).symm ▸ hb
          rw [hφKe n ⟨a, ha'⟩ ⟨b, hb'⟩] at hed
          have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
          have h2 : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
          have h3 : (n + 2) ^ G.deg ≤ u ∧ u < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) := by omega
          have hsu : u - (n + 2) ^ G.deg = a := by omega
          have hsw : w - (n + 2) ^ G.deg = b := by omega
          dsimp only [ode2Edge]
          simp only [he, h1, h2, h3, true_and, ↓reduceDIte, hsu, hsw, hed]
        · have ha' : a < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ ha
          have hb' : b < ((ode2HP G K H).circ n).width := ((ode2HP G K H).hwidth n).symm ▸ hb
          rw [hφHe n ⟨a, ha'⟩ ⟨b, hb'⟩] at hed
          rw [hweq, ode2Edge_H G K H n e.1 u idx b he hidx hb]
          have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
          have hsu : u - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) =
              idx * (n + 2) ^ H.deg + a := by omega
          have hdiv : (idx * (n + 2) ^ H.deg + a) / (n + 2) ^ H.deg = idx := by
            rw [mul_comm, Nat.mul_add_div hWH, Nat.div_eq_of_lt ha, add_zero]
          have hmod : (idx * (n + 2) ^ H.deg + a) % (n + 2) ^ H.deg = a := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          have hc : (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) ≤ u ∧
              u < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ∧
              (u - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg = idx := by
            refine ⟨by omega, hueq ▸ ode2u_H_lt hidx ha, by rw [hsu, hdiv]⟩
          simp only [hc, hsu, hdiv, hmod, true_and, ↓reduceIte]; exact hed
        · dsimp only [xEdge] at hx
          by_cases he0 : e.1 = 0
          · simp only [he0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
              ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
            have h1_3 : ∀ j : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) j ![u, w] 1 = u := fun _ ↦ rfl
            have h2_3 : ∀ j : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) j ![u, w] 2 = w := fun _ ↦ rfl
            simp only [ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term,
              Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, h1_3, h2_3] at hx
            rcases hx with ⟨hweq, hlo, hhi⟩ | ⟨j, hj, hweq, hu1 | ⟨hlo, hhi⟩⟩
            · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
              have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
              have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
                omega
              have hc : e.1 = 0 ∧
                  (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                  w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by
                omega
              dsimp only [ode2Edge]
              simp only [he, h1, h2, h3, ↓reduceDIte]
              simp only [hc, true_and, ↓reduceIte, decide_eq_true_eq]
              left; omega
            · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
              have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
              have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
                omega
              have hc : e.1 = 0 ∧
                  (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                  w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by
                omega
              dsimp only [ode2Edge]
              simp only [he, h1, h2, h3, ↓reduceDIte]
              simp only [hc, true_and, ↓reduceIte, decide_eq_true_eq]
              right; exact ⟨by omega, Or.inl (by omega)⟩
            · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
              have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
              have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
                omega
              have hc : e.1 = 0 ∧
                  (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                  w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by
                omega
              dsimp only [ode2Edge]
              simp only [he, h1, h2, h3, ↓reduceDIte]
              simp only [hc, true_and, ↓reduceIte, decide_eq_true_eq]
              right; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
          · simp only [he0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
              Bool.and_eq_true, decide_eq_true_eq] at hx
            simp only [ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term,
              Matrix.cons_val_zero, Matrix.cons_val_one] at hx
            have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) := by
              omega
            have hc1 : 1 ≤ e.1 ∧
                (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by omega
            dsimp only [ode2Edge]
            simp only [he, h1, h2, h3, ↓reduceDIte]
            simp only [he0, false_and, hc1, true_and, ↓reduceIte, decide_eq_true_eq]
            exact hx.2.2
      · intro h
        dsimp only [ode2Edge] at h; simp only [he, ↓reduceDIte] at h
        by_cases hwG : w < (n + 2) ^ G.deg
        · simp only [hwG, ↓reduceDIte] at h
          split_ifs at h with huG
          left; refine ⟨huG, hwG, ?_⟩
          rw [hφGe n ⟨u, ((ode2GP G K H).hwidth n).symm ▸ huG⟩
            ⟨w, ((ode2GP G K H).hwidth n).symm ▸ hwG⟩]; exact h
        · simp only [hwG, ↓reduceDIte] at h
          by_cases hwK : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)
          · simp only [hwK, ↓reduceDIte] at h
            split_ifs at h with huK
            right; left
            refine ⟨w - (n + 2) ^ G.deg, by omega, u - (n + 2) ^ G.deg, by omega,
              by omega, by omega, ?_⟩
            have huK' : u - (n + 2) ^ G.deg < ((ode2KT G K H).circ n).width :=
              ((ode2KT G K H).hwidth n).symm ▸
                (by omega : u - (n + 2) ^ G.deg < (n + 2) ^ (K.deg + 2))
            have hwK' : w - (n + 2) ^ G.deg < ((ode2KT G K H).circ n).width :=
              ((ode2KT G K H).hwidth n).symm ▸
                (by omega : w - (n + 2) ^ G.deg < (n + 2) ^ (K.deg + 2))
            rw [hφKe n ⟨u - (n + 2) ^ G.deg, huK'⟩ ⟨w - (n + 2) ^ G.deg, hwK'⟩]
            exact h
          · simp only [hwK, ↓reduceDIte] at h
            by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg
            · simp only [hwH, ↓reduceDIte] at h
              split_ifs at h with huH
              have hWH : 0 < (n + 2) ^ H.deg := Nat.pos_of_ne_zero (by positivity)
              let idx := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg
              let b := (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
              let a := (u - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) % (n + 2) ^ H.deg
              have hidx : idx < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
              have ha : a < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
              have hb : b < (n + 2) ^ H.deg := Nat.mod_lt _ hWH
              right; right; left
              refine ⟨idx, hidx, b, hb, a, ha, ?_, ?_, ?_⟩
              · have := Nat.div_add_mod (u - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                  ((n + 2) ^ H.deg)
                have hd : (u - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2))) / (n + 2) ^ H.deg =
                    idx := huH.2.2
                rw [hd, mul_comm] at this; dsimp [a]; omega
              · have := Nat.div_add_mod (w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2)))
                  ((n + 2) ^ H.deg)
                rw [mul_comm] at this; dsimp [idx, b]; omega
              · rw [hφHe n ⟨a, ((ode2HP G K H).hwidth n).symm ▸ ha⟩
                  ⟨b, ((ode2HP G K H).hwidth n).symm ▸ hb⟩]; exact h
            · simp only [hwH, ↓reduceDIte] at h
              right; right; right
              dsimp only [xEdge]
              by_cases he0 : e.1 = 0
              · have hc0 : (e.1 = 0 ∧
                    (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                    w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) ↔
                    w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n := by
                  omega
                have hnot1 : ¬(1 ≤ e.1 ∧
                    (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                    w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by
                  omega
                simp only [hc0, hnot1, ↓reduceIte] at h
                split_ifs at h with hle
                rw [decide_eq_true_eq] at h
                simp only [he0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  ArithFormula.eval_lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                have h1_3 : ∀ j : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) j ![u, w] 1 = u := fun _ ↦ rfl
                have h2_3 : ∀ j : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) j ![u, w] 2 = w := fun _ ↦ rfl
                simp only [ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term,
                  Fin.cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, h1_3, h2_3]
                rcases h with ⟨hL0, hlo, hhi⟩ | ⟨hL1, hu1 | ⟨hlo, hhi⟩⟩
                · left; omega
                · right
                  refine ⟨w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) - 1,
                    by omega, by omega, Or.inl (by omega)⟩
                · right
                  refine ⟨w - ((n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg) - 1,
                    by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
              · have hnot0 : ¬(e.1 = 0 ∧
                    (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg ≤ w ∧
                    w ≤ (n + 2) ^ G.deg + (n + 2) ^ (K.deg + 2) + n * (n + 2) ^ H.deg + n) := by
                  omega
                simp only [hnot0, ↓reduceIte] at h
                split_ifs at h with hc1
                rw [decide_eq_true_eq] at h
                simp only [he0, ↓reduceIte, ArithFormula.eval, ArithFormula.eval_and,
                  Bool.and_eq_true, decide_eq_true_eq]
                simp only [ArithTerm.eval, offXt, offHt, WGt, WKTt, WHt, eval_powAdd2Term,
                  Matrix.cons_val_zero, Matrix.cons_val_one]
                exact ⟨hc1.2.1, hc1.2.2, h⟩
    · by_cases heD : e.1 = ode2Depth G K H
      · -- Layer `D + 1` edges
        let kLeOut : ArithFormula 1 :=
          .or (.eq (.var 0) (.const 0))
            (.ex WK0t (.and (.eq (.add (.var 0) (.const 1)) (.var 1)) (φKout.relabel (fun _ ↦ 0))))
        let h0Out : ArithFormula 0 :=
          .ex WHt (.and (.eq (.var 0) (.const 0)) (φHout.relabel (fun _ ↦ 0)))
        refine ⟨.or
          (.and (.lt (.var 1) WGt) (.eq (.var 0) (.var 1)))
          (.or
            (.ex (.add WK0t (.const 1))
              (.and (.eq (.var 2) (.add WGt (.var 0)))
                (.or
                  (.and (kLeOut.relabel (fun _ ↦ 0))
                    (.or
                      (.ex WK0t (.and (.eq (.add (.var 0) (.const 1)) (.var 1))
                        (.eq (.var 2) (.add WGt (.mul (.const 2) (.var 0))))))
                      (.ex WK0t (.and (φKout.relabel (fun _ ↦ 0))
                        (.and (.le (.var 1) (.var 0))
                          (.eq (.var 2) (.add (.add WGt (.mul (.const 2) (.var 0)))
                            (.const 1))))))))
                  (.and (.not (kLeOut.relabel (fun _ ↦ 0))) (.eq (.var 1) offFt)))))
            (.or
              (.ex .nParam
                (.and (.eq (.var 2) (.add (.add (.add WGt WK0t) (.const 1)) (.var 0)))
                  (.or
                    (.and (h0Out.relabel Fin.elim0)
                      (.eq (.var 1) (.add offHt (.mul (.var 0) WHt))))
                    (.and (.not (h0Out.relabel Fin.elim0)) (.eq (.var 1) offFt)))))
              (.or
                (.ex (.add .nParam (.const 1))
                  (.and (.eq (.var 2) (.add offLX1t (.var 0)))
                    (.eq (.var 1) (.add offXt (.var 0)))))
                (.and (.eq (.var 1) offF1t) (.eq (.var 0) offFt))))),
          fun n u w ↦ ?_⟩
        rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
        have hkLe_iff : ∀ M : ℕ,
            kLeOut.eval n (fun _ ↦ M) = true ↔ M ≤ ((ode2KP G K H).circ n).outWidth := by
          intro M
          simp only [kLeOut, ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          have hc : ∀ m : ℕ, ((Fin.cons m fun _ : Fin 1 ↦ M) ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) =
              fun _ ↦ m := fun _ ↦ by funext _; rfl
          simp only [ArithTerm.eval, WK0t, eval_powAdd2Term, Fin.cons_zero, Fin.cons_one, hc]
          constructor
          · rintro (rfl | ⟨m, hmW, hm1, hko⟩)
            · omega
            · have := (h1K n m).mp ⟨hmW, hko⟩; omega
          · intro hle
            by_cases hM0 : M = 0
            · exact Or.inl hM0
            · obtain ⟨hmW, hko⟩ := (h1K n (M - 1)).mpr (by omega)
              exact Or.inr ⟨M - 1, hmW, by omega, hko⟩
        have hh0_iff : h0Out.eval n Fin.elim0 = true ↔ 0 < ((ode2HP G K H).circ n).outWidth := by
          simp only [h0Out, ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
            Bool.and_eq_true, decide_eq_true_eq]
          have hc : ∀ r : ℕ, (Fin.cons r Fin.elim0 ∘ fun _ : Fin 1 ↦ (0 : Fin 1)) = fun _ ↦ r :=
            fun _ ↦ by funext _; rfl
          simp only [ArithTerm.eval, WHt, eval_powAdd2Term, Fin.cons_zero, hc]
          constructor
          · rintro ⟨r, hrW, rfl, hho⟩; exact (h1H n 0).mp ⟨hrW, hho⟩
          · intro hpos; obtain ⟨hrW, hho⟩ := (h1H n 0).mpr hpos; exact ⟨0, hrW, rfl, hho⟩
        rw [Bool.eq_iff_iff]
        simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
          ArithFormula.eval_relabel, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq]
        have h1_3 : ∀ a : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) a ![u, w] 1 = u := fun _ ↦ rfl
        have h2_3 : ∀ a : ℕ, @Fin.cons 2 (fun _ ↦ ℕ) a ![u, w] 2 = w := fun _ ↦ rfl
        have h2_4 : ∀ a b : ℕ, @Fin.cons 3 (fun _ ↦ ℕ) a (@Fin.cons 2 (fun _ ↦ ℕ) b ![u, w]) 2 =
            u := fun _ _ ↦ rfl
        have hcK_le : ∀ M : ℕ,
            (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w] ∘ fun _ : Fin 1 ↦ (0 : Fin 3)) = fun _ ↦ M :=
          fun _ ↦ by funext _; rfl
        have hcK_j : ∀ j M : ℕ,
            (@Fin.cons 3 (fun _ ↦ ℕ) j (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w]) ∘
              fun _ : Fin 1 ↦ (0 : Fin 4)) = fun _ ↦ j := fun _ _ ↦ by funext _; rfl
        have hcH0 : ∀ idx : ℕ, (@Fin.cons 2 (fun _ ↦ ℕ) idx ![u, w] ∘ Fin.elim0) = Fin.elim0 :=
          fun _ ↦ by funext k; exact Fin.elim0 k
        simp only [ArithTerm.eval, WGt, WK0t, WKTt, WHt, offHt, offXt, offFt, offLX1t, offF1t,
          eval_powAdd2Term, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          h1_3, h2_3, h2_4, hcK_le, hcK_j, hcH0, hkLe_iff, hh0_iff, Bool.eq_false_iff]
        change _ ↔ ode2Edge G K H n e.1 u w = true
        dsimp only [ode2Edge]
        simp only [he, ↓reduceDIte]
        simp only [heD, ↓reduceIte]
        constructor
        · rintro (⟨hwG, huw⟩ |
            ⟨M, hM, hweq, ⟨hMo, ⟨m, hmW, hm1, hueq⟩ | ⟨j, hjW, hjo, hMj, hueq⟩⟩ | ⟨hMgt, hueq⟩⟩ |
            ⟨idx, hidx, hweq, ⟨h0, hueq⟩ | ⟨hn0, hueq⟩⟩ |
            ⟨L, hL, hweq, hueq⟩ | ⟨hweq, hueq⟩)
          · simp only [hwG, ↓reduceIte, huw, decide_true]
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg := by omega
            have hsub : w - (n + 2) ^ G.deg = M := by omega
            simp only [h1, h2, ↓reduceIte, hsub, hMo, decide_eq_true_eq]
            left; exact ⟨by omega, by omega⟩
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg := by omega
            have hsub : w - (n + 2) ^ G.deg = M := by omega
            have hjo' := (h1K n j).mp ⟨hjW, hjo⟩
            simp only [h1, h2, ↓reduceIte, hsub, hMo, decide_eq_true_eq]
            right; exact ⟨j, hjo', hMj, by omega⟩
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg := by omega
            have hsub : w - (n + 2) ^ G.deg = M := by omega
            have hnle : ¬(M ≤ ((ode2KP G K H).circ n).outWidth) :=
              fun hc ↦ hMgt ((hkLe_iff M).mpr hc)
            simp only [h1, h2, ↓reduceIte, hsub, hnle, decide_eq_true_eq]; exact hueq
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg) := by omega
            have h3 : w < (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n := by omega
            have hsub : w - ((n + 2) ^ G.deg + (n + 2) ^ K.deg + 1) = idx := by omega
            simp only [h1, h2, h3, ↓reduceIte, hsub, h0, decide_eq_true_eq]; exact hueq
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg) := by omega
            have h3 : w < (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n := by omega
            have hsub : w - ((n + 2) ^ G.deg + (n + 2) ^ K.deg + 1) = idx := by omega
            have h0f : ¬(0 < ((ode2HP G K H).circ n).outWidth) := fun hc ↦ hn0 (hh0_iff.mpr hc)
            simp only [h1, h2, h3, ↓reduceIte, h0f, decide_eq_true_eq]; exact hueq
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n) := by omega
            have h4 : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n + n := by omega
            have hsub : w - ((n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n) = L := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, hsub, decide_eq_true_eq]; exact hueq
          · have h1 : ¬(w < (n + 2) ^ G.deg) := by omega
            have h2 : ¬(w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg) := by omega
            have h3 : ¬(w < (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n) := by omega
            have h4 : ¬(w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n + n) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]
            simp only [hweq, ↓reduceIte, decide_eq_true_eq]; exact hueq
        · intro h
          by_cases hwG : w < (n + 2) ^ G.deg
          · simp only [hwG, ↓reduceIte, decide_eq_true_eq] at h
            exact Or.inl ⟨hwG, h⟩
          · simp only [hwG, ↓reduceIte] at h
            by_cases hwK : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg
            · simp only [hwK, ↓reduceIte] at h
              set M := w - (n + 2) ^ G.deg
              right; left; refine ⟨M, by omega, by omega, ?_⟩
              by_cases hMo : M ≤ ((ode2KP G K H).circ n).outWidth
              · simp only [hMo, ↓reduceIte, decide_eq_true_eq] at h
                left; refine ⟨hMo, ?_⟩
                rcases h with ⟨hM1, hueq⟩ | ⟨j, hjo, hMj, hueq⟩
                · left; refine ⟨M - 1, by omega, by omega, by omega⟩
                · obtain ⟨hjW, hjf⟩ := (h1K n j).mpr hjo
                  right; exact ⟨j, hjW, hjf, hMj, by omega⟩
              · simp only [hMo, ↓reduceIte, decide_eq_true_eq] at h
                right; exact ⟨fun hc ↦ hMo ((hkLe_iff M).mp hc), h⟩
            · simp only [hwK, ↓reduceIte] at h
              by_cases hwH : w < (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n
              · simp only [hwH, ↓reduceIte] at h
                let idx := w - ((n + 2) ^ G.deg + (n + 2) ^ K.deg + 1)
                right; right; left; refine ⟨idx, by omega, by omega, ?_⟩
                by_cases h0 : 0 < ((ode2HP G K H).circ n).outWidth
                · simp only [h0, ↓reduceIte, decide_eq_true_eq] at h; exact Or.inl ⟨h0, h⟩
                · simp only [h0, ↓reduceIte, decide_eq_true_eq] at h
                  exact Or.inr ⟨fun hc ↦ h0 (hh0_iff.mp hc), h⟩
              · simp only [hwH, ↓reduceIte] at h
                by_cases hwX : w ≤ (n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n + n
                · simp only [hwX, ↓reduceIte, decide_eq_true_eq] at h
                  right; right; right; left
                  exact ⟨w - ((n + 2) ^ G.deg + (n + 2) ^ K.deg + 1 + n), by omega, by omega, h⟩
                · simp only [hwX, ↓reduceIte] at h
                  split_ifs at h with hF1
                  rw [decide_eq_true_eq] at h
                  right; right; right; right; exact ⟨hF1, h⟩
      · by_cases heD1 : e.1 = ode2Depth G K H + 1
        · -- Layer `D + 2` edges
          refine ⟨.or
            (.ex (.add WK0t (.const 1)) (.ex (.add .nParam (.const 1)) (.ex WGt
              (.and (.eq (.var 4) (.add (.mul (.add (.mul (.var 2) (.add .nParam (.const 1)))
                  (.var 1)) WGt) (.var 0)))
                (.or (.eq (.var 3) (.add WGt (.var 2)))
                  (.or (.eq (.var 3) (.add offLX1t (.var 1)))
                    (.or (.and (φGout.relabel (fun _ ↦ 0)) (.eq (.var 3) (.var 0)))
                      (.and (.not (φGout.relabel (fun _ ↦ 0))) (.eq (.var 3) offF1t)))))))))
            (.ex (.add WK0t (.const 1)) (.ex (.add .nParam (.const 1)) (.ex .nParam
              (.and (.eq (.var 4) (.add (.add (.mul S1t WGt)
                  (.mul (.add (.mul (.var 2) (.add .nParam (.const 1))) (.var 1)) .nParam))
                  (.var 0)))
                (.or (.eq (.var 3) (.add WGt (.var 2)))
                  (.or (.eq (.var 3) (.add offLX1t (.var 1)))
                    (.eq (.var 3) (.add (.add (.add WGt WK0t) (.const 1)) (.var 0))))))))),
            fun n u w ↦ ?_⟩
          rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
          have h2_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 2 = M := fun _ _ _ ↦ rfl
          have h3_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 3 = u := fun _ _ _ ↦ rfl
          have h4_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 4 = w := fun _ _ _ ↦ rfl
          have hcG5 : ∀ r L M : ℕ,
              (@Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) ∘ fun _ : Fin 1 ↦ (0 : Fin 5)) =
              fun _ ↦ r := fun _ _ _ ↦ by funext _; rfl
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_relabel,
            Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            Bool.eq_false_iff]
          simp only [ArithTerm.eval, WGt, WK0t, offLX1t, offF1t, S1t,
            eval_powAdd2Term, Fin.cons_zero, Fin.cons_one, h2_5, h3_5, h4_5, hcG5]
          change _ ↔ ode2Edge G K H n e.1 u w = true
          dsimp only [ode2Edge]
          simp only [he, ↓reduceDIte]
          simp only [heD, ↓reduceIte]
          simp only [heD1, ↓reduceIte]
          have hWG : 0 < (n + 2) ^ G.deg := Nat.pos_of_ne_zero (by positivity)
          constructor
          · rintro (⟨M, hM, L, hL, r, hr, hweq, hcond⟩ | ⟨M, hM, L, hL, v, hv, hweq, hcond⟩)
            · have hq : M * (n + 1) + L < ((n + 2) ^ K.deg + 1) * (n + 1) := ode2u_q_lt hM hL
              have hwA : w < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg :=
                hweq ▸ ode2u_A_lt hq hr
              have hdiv1 : w / (n + 2) ^ G.deg = M * (n + 1) + L := by
                rw [hweq, mul_comm, Nat.mul_add_div hWG, Nat.div_eq_of_lt hr, add_zero]
              have hmod1 : w % (n + 2) ^ G.deg = r := by
                rw [hweq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
              have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
                rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hL, add_zero]
              have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
              simp only [hwA, ↓reduceIte, hdiv1, hmod1, hdiv2, hmod2, decide_eq_true_eq]
              rcases hcond with h1 | h2 | ⟨hgo, h3⟩ | ⟨hngo, h4⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl ⟨(h1G n r).mp ⟨hr, hgo⟩, h3⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨fun hc ↦ hngo ((h1G n r).mpr hc).2, h4⟩))
            · have hn : 0 < n := by omega
              have hq : M * (n + 1) + L < ((n + 2) ^ K.deg + 1) * (n + 1) := ode2u_q_lt hM hL
              have hwA : ¬(w < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg) := by omega
              have hwB : w < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg +
                  ((n + 2) ^ K.deg + 1) * (n + 1) * n := by
                have hlt := ode2u_A_lt hq hv; omega
              have hsub : w - ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg =
                  (M * (n + 1) + L) * n + v := by omega
              have hdiv1 : ((M * (n + 1) + L) * n + v) / n = M * (n + 1) + L := by
                rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, add_zero]
              have hmod1 : ((M * (n + 1) + L) * n + v) % n = v := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
              have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
                rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hL, add_zero]
              have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
              simp only [hwA, hwB, ↓reduceIte, hsub, hdiv1, hmod1, hdiv2, hmod2, decide_eq_true_eq]
              exact hcond
          · intro h
            by_cases hwA : w < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg
            · simp only [hwA, ↓reduceIte, decide_eq_true_eq] at h
              let q := w / (n + 2) ^ G.deg; let r := w % (n + 2) ^ G.deg
              let M := q / (n + 1); let L := q % (n + 1)
              have hr : r < (n + 2) ^ G.deg := Nat.mod_lt _ hWG
              have hq : q < ((n + 2) ^ K.deg + 1) * (n + 1) :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hwA)
              have hM : M < (n + 2) ^ K.deg + 1 :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
              have hL : L < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
              have hweq : w = (M * (n + 1) + L) * (n + 2) ^ G.deg + r := by
                dsimp [M, L, q, r]
                rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1),
                  mul_comm q ((n + 2) ^ G.deg), Nat.div_add_mod w ((n + 2) ^ G.deg)]
              left; refine ⟨M, hM, L, hL, r, hr, hweq, ?_⟩
              rcases h with h1 | h2 | ⟨hro, h3⟩ | ⟨hnro, h4⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl ⟨((h1G n r).mpr hro).2, h3⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨fun hc ↦ hnro ((h1G n r).mp ⟨hr, hc⟩), h4⟩))
            · simp only [hwA, ↓reduceIte] at h
              split_ifs at h with hwB
              rw [decide_eq_true_eq] at h
              have hn : 0 < n := by
                by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
                have hsn : ((n + 2) ^ K.deg + 1) * (n + 1) * n = 0 := by rw [hn0, mul_zero]
                omega
              let w' := w - ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg
              let q := w' / n; let v := w' % n
              let M := q / (n + 1); let L := q % (n + 1)
              have hv : v < n := Nat.mod_lt _ hn
              have hq : q < ((n + 2) ^ K.deg + 1) * (n + 1) := by
                have hw'lt : w' < n * (((n + 2) ^ K.deg + 1) * (n + 1)) := by
                  dsimp [w']; rw [mul_comm n _]; omega
                exact Nat.div_lt_of_lt_mul hw'lt
              have hM : M < (n + 2) ^ K.deg + 1 :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
              have hL : L < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
              have hweq : w = ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg +
                  (M * (n + 1) + L) * n + v := by
                have hw'eq : (M * (n + 1) + L) * n + v = w' := by
                  dsimp [M, L, q, v]
                  rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1), mul_comm q n,
                    Nat.div_add_mod w' n]
                dsimp [w'] at hw'eq; omega
              right; exact ⟨M, hM, L, hL, v, hv, hweq, h⟩
        · -- Layer `D + 3` edges
          refine ⟨.or
            (.ex (.add WK0t (.const 1)) (.ex (.add .nParam (.const 1)) (.ex WGt
              (.and (.eq (.var 3) (.add (.mul (.add (.mul (.var 2) (.add .nParam (.const 1)))
                  (.var 1)) WGt) (.var 0)))
                (.eq (.var 4) (.add (.mul (.var 2) (.var 1)) (.var 0)))))))
            (.ex (.add WK0t (.const 1)) (.ex (.add .nParam (.const 1)) (.ex .nParam
              (.and (.eq (.var 3) (.add (.add (.mul S1t WGt)
                  (.mul (.add (.mul (.var 2) (.add .nParam (.const 1))) (.var 1)) .nParam))
                  (.var 0)))
                (.and (.le (.const 1) (.var 2))
                  (.and (.lt (.var 0) (.var 1))
                    (.eq (.add (.var 4) (.mul (.var 2) (.add (.var 0) (.const 1))))
                      (.mul (.var 2) (.var 1))))))))),
            fun n u w ↦ ?_⟩
          rcases u with ⟨u, _⟩; rcases w with ⟨w, _⟩
          have h2_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 2 = M := fun _ _ _ ↦ rfl
          have h3_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 3 = u := fun _ _ _ ↦ rfl
          have h4_5 : ∀ r L M : ℕ,
              @Fin.cons 4 (fun _ ↦ ℕ) r (@Fin.cons 3 (fun _ ↦ ℕ) L
                (@Fin.cons 2 (fun _ ↦ ℕ) M ![u, w])) 4 = w := fun _ _ _ ↦ rfl
          rw [Bool.eq_iff_iff]
          simp only [ArithFormula.eval, ArithFormula.eval_and, ArithFormula.eval_lt,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          simp only [ArithTerm.eval, WGt, WK0t, S1t, eval_powAdd2Term,
            Fin.cons_zero, Fin.cons_one, h2_5, h3_5, h4_5]
          change _ ↔ ode2Edge G K H n e.1 u w = true
          dsimp only [ode2Edge]
          simp only [he, ↓reduceDIte]
          simp only [heD, heD1, ↓reduceIte]
          have hWG : 0 < (n + 2) ^ G.deg := Nat.pos_of_ne_zero (by positivity)
          constructor
          · rintro (⟨M, hM, L, hL, r, hr, hueq, hweq⟩ |
              ⟨M, hM, L, hL, v, hv, hueq, hM1, hvL, hweq⟩)
            · have hq : M * (n + 1) + L < ((n + 2) ^ K.deg + 1) * (n + 1) := ode2u_q_lt hM hL
              have huA : u < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg :=
                hueq ▸ ode2u_A_lt hq hr
              have hdiv1 : u / (n + 2) ^ G.deg = M * (n + 1) + L := by
                rw [hueq, mul_comm, Nat.mul_add_div hWG, Nat.div_eq_of_lt hr, add_zero]
              have hmod1 : u % (n + 2) ^ G.deg = r := by
                rw [hueq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
              have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
                rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hL, add_zero]
              have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
              simp only [huA, ↓reduceIte, hdiv1, hmod1, hdiv2, hmod2, decide_eq_true_eq]
              exact hweq
            · have hn : 0 < n := by omega
              have hq : M * (n + 1) + L < ((n + 2) ^ K.deg + 1) * (n + 1) := ode2u_q_lt hM hL
              have huA : ¬(u < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg) := by omega
              have huB : u < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg +
                  ((n + 2) ^ K.deg + 1) * (n + 1) * n := by
                have hlt := ode2u_A_lt hq hv; omega
              have hsub : u - ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg =
                  (M * (n + 1) + L) * n + v := by omega
              have hdiv1 : ((M * (n + 1) + L) * n + v) / n = M * (n + 1) + L := by
                rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hv, add_zero]
              have hmod1 : ((M * (n + 1) + L) * n + v) % n = v := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
              have hdiv2 : (M * (n + 1) + L) / (n + 1) = M := by
                rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hL, add_zero]
              have hmod2 : (M * (n + 1) + L) % (n + 1) = L := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hL]
              simp only [huA, huB, ↓reduceIte, hsub, hdiv1, hmod1, hdiv2, hmod2, decide_eq_true_eq]
              exact ⟨hM1, hvL, hweq⟩
          · intro h
            by_cases huA : u < ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg
            · simp only [huA, ↓reduceIte, decide_eq_true_eq] at h
              let q := u / (n + 2) ^ G.deg; let r := u % (n + 2) ^ G.deg
              let M := q / (n + 1); let L := q % (n + 1)
              have hr : r < (n + 2) ^ G.deg := Nat.mod_lt _ hWG
              have hq : q < ((n + 2) ^ K.deg + 1) * (n + 1) :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact huA)
              have hM : M < (n + 2) ^ K.deg + 1 :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
              have hL : L < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
              have hueq : u = (M * (n + 1) + L) * (n + 2) ^ G.deg + r := by
                dsimp [M, L, q, r]
                rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1),
                  mul_comm q ((n + 2) ^ G.deg), Nat.div_add_mod u ((n + 2) ^ G.deg)]
              left; exact ⟨M, hM, L, hL, r, hr, hueq, h⟩
            · simp only [huA, ↓reduceIte] at h
              split_ifs at h with huB
              rw [decide_eq_true_eq] at h
              have hn : 0 < n := by
                by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
                have hsn : ((n + 2) ^ K.deg + 1) * (n + 1) * n = 0 := by rw [hn0, mul_zero]
                omega
              let u' := u - ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg
              let q := u' / n; let v := u' % n
              let M := q / (n + 1); let L := q % (n + 1)
              have hv : v < n := Nat.mod_lt _ hn
              have hq : q < ((n + 2) ^ K.deg + 1) * (n + 1) := by
                have hu'lt : u' < n * (((n + 2) ^ K.deg + 1) * (n + 1)) := by
                  dsimp [u']; rw [mul_comm n _]; omega
                exact Nat.div_lt_of_lt_mul hu'lt
              have hM : M < (n + 2) ^ K.deg + 1 :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
              have hL : L < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
              have hueq : u = ((n + 2) ^ K.deg + 1) * (n + 1) * (n + 2) ^ G.deg +
                  (M * (n + 1) + L) * n + v := by
                have hu'eq : (M * (n + 1) + L) * n + v = u' := by
                  dsimp [M, L, q, v]
                  rw [mul_comm M (n + 1), Nat.div_add_mod q (n + 1), mul_comm q n,
                    Nat.div_add_mod u' n]
                dsimp [u'] at hu'eq; omega
              right; exact ⟨M, hM, L, hL, v, hv, hueq, h.1, h.2.1, h.2.2⟩

/-! ### Closure Theorems for `ℓ-ODE₂` and `ℓ-ODE₁` (Propositions 12, 15, 20) -/

/-- **Proposition 15** (`FO`-uniform): `InFOUniformFAC0` is closed under `ℓ-ODE₂`. -/
theorem inFOUniformFAC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFOUniformFAC0 g) (hkf : InFOUniformFAC0 k) (hhf : InFOUniformFAC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InFOUniformFAC0 (lengthODE2 g k h) := by
  obtain ⟨G, hGAC, hGU, hGC⟩ := hg
  obtain ⟨K, hKAC, hKU, hKC⟩ := hkf
  obtain ⟨H, hHAC, hHU, hHC⟩ := hhf
  exact ⟨lengthODE2Fam G K H, lengthODE2Fam_isPureAC G K H hGAC hKAC hHAC,
    lengthODE2Fam_isFOUniform G K H hGU hKU hHU,
    lengthODE2Fam_computes G K H hGC hKC hHC hh hk⟩

/-- **Proposition 12** (`FO`-uniform): `InFOUniformFAC0` is closed under `ℓ-ODE₁`
(the special case `k(y) = 1` of `ℓ-ODE₂`). -/
theorem inFOUniformFAC0_lengthODE1 {p : ℕ} {g : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFOUniformFAC0 g) (hhf : InFOUniformFAC0 h) (hh : ∀ v, h v ≤ 1) :
    InFOUniformFAC0 (lengthODE1 g h) := by
  have heq : lengthODE1 g h = lengthODE2 g (fun _ ↦ 1) h := by
    funext v
    rw [← Fin.cons_self_tail v, lengthODE1_eq_sum, lengthODE2_eq_sum]
    simp
  rw [heq]
  exact inFOUniformFAC0_lengthODE2 hg (inFOUniformFAC0_constOne p) hhf hh
    (fun _ _ _ ↦ Nat.one_ne_zero)

/-- **Proposition 20** (`FO`-uniform): `InFOUniformFTC0` is closed under `ℓ-ODE₂`. -/
theorem inFOUniformFTC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InFOUniformFTC0 g) (hkf : InFOUniformFTC0 k) (hhf : InFOUniformFTC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InFOUniformFTC0 (lengthODE2 g k h) := by
  obtain ⟨G, hGU, hGC⟩ := hg
  obtain ⟨K, hKU, hKC⟩ := hkf
  obtain ⟨H, hHU, hHC⟩ := hhf
  exact ⟨lengthODE2Fam G K H, lengthODE2Fam_isFOUniform G K H hGU hKU hHU,
    lengthODE2Fam_computes G K H hGC hKC hHC hh hk⟩

/-- Non-uniform `FAC⁰` is closed under `ℓ-ODE₂`. -/
theorem inNonUniformFAC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InNonUniformFAC0 g) (hkf : InNonUniformFAC0 k) (hhf : InNonUniformFAC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InNonUniformFAC0 (lengthODE2 g k h) := by
  obtain ⟨G, hGAC, hGC⟩ := hg
  obtain ⟨K, hKAC, hKC⟩ := hkf
  obtain ⟨H, hHAC, hHC⟩ := hhf
  exact ⟨lengthODE2Fam G K H, lengthODE2Fam_isPureAC G K H hGAC hKAC hHAC,
    lengthODE2Fam_computes G K H hGC hKC hHC hh hk⟩

/-- Non-uniform `FTC⁰` is closed under `ℓ-ODE₂`. -/
theorem inNonUniformFTC0_lengthODE2 {p : ℕ} {g k : (Fin p → ℕ) → ℕ} {h : (Fin (p + 1) → ℕ) → ℕ}
    (hg : InNonUniformFTC0 g) (hkf : InNonUniformFTC0 k) (hhf : InNonUniformFTC0 h)
    (hh : ∀ v, h v ≤ 1) (hk : ∀ x y, h (Fin.cons x y) ≠ 0 → k y ≠ 0) :
    InNonUniformFTC0 (lengthODE2 g k h) := by
  obtain ⟨G, hGC⟩ := hg
  obtain ⟨K, hKC⟩ := hkf
  obtain ⟨H, hHC⟩ := hhf
  exact ⟨lengthODE2Fam G K H, lengthODE2Fam_computes G K H hGC hKC hHC hh hk⟩

end Papers.lipics_mfcs_2024_10
