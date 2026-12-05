module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.SymmetryOfInfoCoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Section 4.3 (Part 6): Symmetry of Information Equivalence and `t:OWF-ae`

* `Papers.arxiv_2409_12744.lemma_soiAvgToWorst` (`l:soi-avg-to-worst`, `sec_SoI.tex:325`):
  `AEAvgSoI → AEWorstSoICD`.
* `Papers.arxiv_2409_12744.lemma_soiWorstToAvg` (`l:soi-worst-to-avg`, `sec_SoI.tex:332`):
  `AEWorstSoICD → AEAvgSoI`.
* `Papers.arxiv_2409_12744.thm_OWF_ae` (`t:OWF-ae`, `main.tex:229`):
  five-way equivalence between `¬ ∃ F, IOOneWay F`, `AEAvgCoding`, `AEWorstCodingCD`,
  `AEAvgSoI`, and `AEWorstSoICD`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Computable bad-pair test for `l:soi-avg-to-worst` -/

private lemma computable_nat_pow_const_soi (e : ℕ) : Computable (fun n : ℕ => n ^ e) := by
  have hp : Primrec (fun n : ℕ => n ^ e) := by
    induction e with
    | zero => exact Primrec.const 1
    | succ k ih =>
      exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun n => (Nat.pow_succ n k).symm
  exact hp.to_comp

private lemma computable_poly_eval_soi (p : Polynomial ℕ) :
    Computable (fun m : ℕ => p.eval m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using Primrec.nat_add.to_comp.comp hp hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using
      Primrec.nat_mul.to_comp.comp (Computable.const a) (computable_nat_pow_const_soi n)

private lemma computable_list_any_soi {α β : Type*} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool}
    (hfl : Computable fl) (hfp : Computable₂ fp) :
    Computable fun a => (fl a).any (fp a) := by
  have hstep : Computable₂ (fun (a : α) (sb : Bool × β) => sb.1 || fp a sb.2) :=
    (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
      (hfp.comp Computable.fst (Computable.snd.comp Computable.snd))).of_eq fun _ => rfl
  exact (computable_list_foldl hfl (Computable.const false) hstep).of_eq fun a => by
    have hgen : ∀ (l : List β) (acc : Bool),
        l.foldl (fun s b => s || fp a b) acc = (acc || l.any (fp a)) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b tl ih =>
        intro acc
        simp only [List.foldl_cons, List.any_cons, ih]
        cases acc <;> cases fp a b <;> simp
    exact hgen (fl a) false

private lemma computable_padBits_soi : Computable (fun p : ℕ × List Bool => padBits p.1 p.2) := by
  have hrepFalse : Computable (fun n : ℕ => List.replicate n false) :=
    (ComputableInPolyTime.bitsReplicate false).isComputable.computable
      computable_encUnary Computable.id (fun _ => rfl)
  exact (Primrec.list_append.to_comp.comp Computable.snd
    (hrepFalse.comp (Primrec.nat_sub.to_comp.comp Computable.fst
      (Primrec.list_length.to_comp.comp Computable.snd)))).of_eq fun _ => rfl

private lemma computable_encPairBits_soi :
    Computable (fun xy : List Bool × List Bool => encPair encBits encBits xy) := by
  have hfr : Computable frame := ComputableInPolyTime.frame.isComputable.computable_bits
  exact (Primrec.list_append.to_comp.comp (hfr.comp Computable.fst) Computable.snd).of_eq
    fun xy => by simp [encPair_apply]

private def soiAvgKParam (d α t : ℕ) : ℕ := 2 ^ α * (t + 2) ^ d

private def soiAvgTavg (p_avg pLen pPadPair : Polynomial ℕ) (d t n α : ℕ) : ℕ :=
  p_avg.eval (Nat.pair (n + 1) t + (soiAvgKParam d α t - 1)) +
    pLen.eval (6 * Nat.pair (n + 1) t + 10) +
    pPadPair.eval (t + Nat.pair (n + 1) t)

private def soiAvgBound (cLen t n : ℕ) : ℕ :=
  3 * Nat.pair (n + 1) t + 1 + cLen

private abbrev SoiQ := ((ℕ × ℕ) × ℕ) × (List Bool × List Bool)

private noncomputable def soiAvgBadB (p_avg pLen pPadPair : Polynomial ℕ) (d : ℕ)
    (qa : SoiQ × (ℕ × ℕ)) (b_val : ℕ) : Bool :=
  let t := qa.1.1.1.1
  let n := qa.1.1.1.2
  let α := qa.1.1.2
  let M := Nat.pair (n + 1) t
  let y' := padBits M qa.1.2.2
  let Ta := soiAvgTavg p_avg pLen pPadPair d t n α
  condRKLeBool Ta y' [] b_val && decide (2 ^ (qa.2.2 + b_val) ≤ 2 ^ qa.2.1 * Ta)

private noncomputable def soiAvgBadA (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ)
    (qp : SoiQ × ℕ) (a_val : ℕ) : Bool :=
  let t := qp.1.1.1.1
  let n := qp.1.1.1.2
  let α := qp.1.1.2
  let M := Nat.pair (n + 1) t
  let x' := padBits M qp.1.2.1
  let y' := padBits M qp.1.2.2
  let Ta := soiAvgTavg p_avg pLen pPadPair d t n α
  let B := soiAvgBound cLen t n
  condRKLeBool Ta x' y' a_val &&
    ((List.range (B + 1)).any (soiAvgBadB p_avg pLen pPadPair d (qp.1, (qp.2, a_val))))

private noncomputable def soiAvgBadInner (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ)
    (q : SoiQ) (p : ℕ) : Bool :=
  let t := q.1.1.1
  let n := q.1.1.2
  let α := q.1.2
  let M := Nat.pair (n + 1) t
  let x' := padBits M q.2.1
  let y' := padBits M q.2.2
  let z' := encPair encBits encBits (x', y')
  let Ta := soiAvgTavg p_avg pLen pPadPair d t n α
  let B := soiAvgBound cLen t n
  condRKLeBool Ta z' [] p &&
    !((List.range (B + 1)).any (soiAvgBadA p_avg pLen pPadPair cLen d (q, p)))

private noncomputable def soiAvgBad (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ)
    (t n α : ℕ) (x y : List Bool) (_s : ℕ) : Bool :=
  (List.range (soiAvgBound cLen t n + 1)).any
    (soiAvgBadInner p_avg pLen pPadPair cLen d (((t, n), α), (x, y)))

private lemma computable_soiAvgKParam (d : ℕ) :
    Computable (fun a : ℕ × ℕ => soiAvgKParam d a.1 a.2) := by
  have hpow2 : Computable (fun a : ℕ × ℕ => 2 ^ a.1) := primrec_pow2.to_comp.comp Computable.fst
  have ht2 : Computable (fun a : ℕ × ℕ => a.2 + 2) :=
    Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd)
  have hpowd : Computable (fun a : ℕ × ℕ => (a.2 + 2) ^ d) :=
    (computable_nat_pow_const_soi d).comp ht2
  exact (Primrec.nat_mul.to_comp.comp hpow2 hpowd).of_eq fun _ => rfl

private lemma computable_soiAvgTavg (p_avg pLen pPadPair : Polynomial ℕ) (d : ℕ) :
    Computable (fun a : (ℕ × ℕ) × ℕ => soiAvgTavg p_avg pLen pPadPair d a.1.1 a.1.2 a.2) := by
  have ht : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Computable.fst.comp Computable.fst
  have hn : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.2) := Computable.snd.comp Computable.fst
  have hα : Computable (fun a : (ℕ × ℕ) × ℕ => a.2) := Computable.snd
  have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
  have hk := (computable_soiAvgKParam d).comp (Computable.pair hα ht)
  have hp1 := (computable_poly_eval_soi p_avg).comp
    (Primrec.nat_add.to_comp.comp hM (Primrec.pred.to_comp.comp hk))
  have h6M10 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 6) hM) (Computable.const 10)
  have hp2 := (computable_poly_eval_soi pLen).comp h6M10
  have hp3 := (computable_poly_eval_soi pPadPair).comp (Primrec.nat_add.to_comp.comp ht hM)
  exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hp1 hp2) hp3).of_eq
    fun _ => rfl

private lemma computable_soiAvgBound (cLen : ℕ) :
    Computable (fun a : ℕ × ℕ => soiAvgBound cLen a.1 a.2) := by
  have hM := Primrec₂.natPair.to_comp.comp
    (Primrec.succ.to_comp.comp Computable.snd) Computable.fst
  have h3M1 := Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 3) hM) (Computable.const 1)
  exact (Primrec.nat_add.to_comp.comp h3M1 (Computable.const cLen)).of_eq fun _ => rfl

private lemma computable_soiQ_Ta (p_avg pLen pPadPair : Polynomial ℕ) (d : ℕ) :
    Computable (fun q : SoiQ => soiAvgTavg p_avg pLen pPadPair d q.1.1.1 q.1.1.2 q.1.2) :=
  (computable_soiAvgTavg p_avg pLen pPadPair d).comp Computable.fst

private lemma computable_soiQ_M :
    Computable (fun q : SoiQ => Nat.pair (q.1.1.2 + 1) q.1.1.1) :=
  Primrec₂.natPair.to_comp.comp
    (Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
    (Computable.fst.comp (Computable.fst.comp Computable.fst))

private lemma computable_soiQ_x' :
    Computable (fun q : SoiQ => padBits (Nat.pair (q.1.1.2 + 1) q.1.1.1) q.2.1) := by
  have hx : Computable (fun q : SoiQ => q.2.1) := Computable.fst.comp Computable.snd
  exact (computable_padBits_soi.comp (Computable.pair computable_soiQ_M hx)).of_eq fun _ => rfl

private lemma computable_soiQ_y' :
    Computable (fun q : SoiQ => padBits (Nat.pair (q.1.1.2 + 1) q.1.1.1) q.2.2) := by
  have hy : Computable (fun q : SoiQ => q.2.2) := Computable.snd.comp Computable.snd
  exact (computable_padBits_soi.comp (Computable.pair computable_soiQ_M hy)).of_eq fun _ => rfl

private lemma computable_soiQ_range (cLen : ℕ) :
    Computable (fun q : SoiQ => List.range (soiAvgBound cLen q.1.1.1 q.1.1.2 + 1)) :=
  Primrec.list_range.to_comp.comp
    (Primrec.succ.to_comp.comp ((computable_soiAvgBound cLen).comp
      (Computable.fst.comp Computable.fst)))

private lemma computable_soiAvgBadB (p_avg pLen pPadPair : Polynomial ℕ) (d : ℕ) :
    Computable₂ (soiAvgBadB p_avg pLen pPadPair d) := by
  have hTa := computable_soiQ_Ta p_avg pLen pPadPair d
  have hy' := computable_soiQ_y'
  have hq : Computable (fun p : (SoiQ × (ℕ × ℕ)) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hp_val : Computable (fun p : (SoiQ × (ℕ × ℕ)) × ℕ => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have ha_val : Computable (fun p : (SoiQ × (ℕ × ℕ)) × ℕ => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hb_val : Computable (fun p : (SoiQ × (ℕ × ℕ)) × ℕ => p.2) := Computable.snd
  have hrk := computable_condRKLeBool.comp
    (Computable.pair (Computable.pair (hTa.comp hq) (hy'.comp hq))
      (Computable.pair (Computable.const ([] : List Bool)) hb_val))
  have hlhs := primrec_pow2.to_comp.comp (Primrec.nat_add.to_comp.comp ha_val hb_val)
  have hrhs := Primrec.nat_mul.to_comp.comp (primrec_pow2.to_comp.comp hp_val) (hTa.comp hq)
  have hle := (PrimrecPred.decide Primrec.nat_le).to_comp.comp (Computable.pair hlhs hrhs)
  exact (Primrec.and.to_comp.comp hrk hle).to₂.of_eq fun _ => rfl

private lemma computable_soiAvgBadA (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ) :
    Computable₂ (soiAvgBadA p_avg pLen pPadPair cLen d) := by
  have hTa := computable_soiQ_Ta p_avg pLen pPadPair d
  have hx' := computable_soiQ_x'
  have hy' := computable_soiQ_y'
  have hr := computable_soiQ_range cLen
  have hq : Computable (fun p : (SoiQ × ℕ) × ℕ => p.1.1) := Computable.fst.comp Computable.fst
  have hp_val : Computable (fun p : (SoiQ × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have ha_val : Computable (fun p : (SoiQ × ℕ) × ℕ => p.2) := Computable.snd
  have hrk := computable_condRKLeBool.comp
    (Computable.pair (Computable.pair (hTa.comp hq) (hx'.comp hq))
      (Computable.pair (hy'.comp hq) ha_val))
  have hanyB := (computable_list_any_soi (hr.comp Computable.fst)
    (computable_soiAvgBadB p_avg pLen pPadPair d)).comp
      (Computable.pair hq (Computable.pair hp_val ha_val))
  exact (Primrec.and.to_comp.comp hrk hanyB).to₂.of_eq fun _ => rfl

private lemma computable_soiAvgBadInner (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ) :
    Computable₂ (soiAvgBadInner p_avg pLen pPadPair cLen d) := by
  have hTa := computable_soiQ_Ta p_avg pLen pPadPair d
  have hz' : Computable (fun q : SoiQ => encPair encBits encBits
      (padBits (Nat.pair (q.1.1.2 + 1) q.1.1.1) q.2.1,
       padBits (Nat.pair (q.1.1.2 + 1) q.1.1.1) q.2.2)) :=
    computable_encPairBits_soi.comp (Computable.pair computable_soiQ_x' computable_soiQ_y')
  have hq : Computable (fun qp : SoiQ × ℕ => qp.1) := Computable.fst
  have hp_val : Computable (fun qp : SoiQ × ℕ => qp.2) := Computable.snd
  have hrk := computable_condRKLeBool.comp
    (Computable.pair (Computable.pair (hTa.comp hq) (hz'.comp hq))
      (Computable.pair (Computable.const ([] : List Bool)) hp_val))
  have hanyA := computable_list_any_soi ((computable_soiQ_range cLen).comp hq)
    (computable_soiAvgBadA p_avg pLen pPadPair cLen d)
  exact (Primrec.and.to_comp.comp hrk (Primrec.not.to_comp.comp hanyA)).to₂.of_eq fun _ => rfl

private lemma computable_soiAvgBad (p_avg pLen pPadPair : Polynomial ℕ) (cLen d : ℕ) :
    Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      soiAvgBad p_avg pLen pPadPair cLen d a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2) := by
  have hmain := computable_list_any_soi (computable_soiQ_range cLen)
    (computable_soiAvgBadInner p_avg pLen pPadPair cLen d)
  have hproj : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      (a.1, a.2.1)) :=
    Computable.pair Computable.fst (Computable.fst.comp Computable.snd)
  exact (hmain.comp hproj).of_eq fun _ => rfl

private lemma soiAvgBad_iff (p_avg pLen pPadPair : Polynomial ℕ) (cLen d t n α : ℕ)
    (x y : List Bool)
    (hTa2 : 2 ≤ soiAvgTavg p_avg pLen pPadPair d t n α)
    (h_xy : condRK (soiAvgTavg p_avg pLen pPadPair d t n α)
      (padBits (Nat.pair (n + 1) t) x) (padBits (Nat.pair (n + 1) t) y) ≤
        (soiAvgBound cLen t n : ℕ∞))
    (h_z : rk (soiAvgTavg p_avg pLen pPadPair d t n α)
      (encPair encBits encBits
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)) ≤
        (soiAvgBound cLen t n : ℕ∞))
    (h_y : rk (soiAvgTavg p_avg pLen pPadPair d t n α)
      (padBits (Nat.pair (n + 1) t) y) ≤ (soiAvgBound cLen t n : ℕ∞)) (s : ℕ) :
    soiAvgBad p_avg pLen pPadPair cLen d t n α x y s = true ↔
      ¬ ((condRK (soiAvgTavg p_avg pLen pPadPair d t n α)
            (padBits (Nat.pair (n + 1) t) x) (padBits (Nat.pair (n + 1) t) y) ≠ ⊤ ∧
          rk (soiAvgTavg p_avg pLen pPadPair d t n α)
            (encPair encBits encBits
              (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)) ≠ ⊤ ∧
          rk (soiAvgTavg p_avg pLen pPadPair d t n α)
            (padBits (Nat.pair (n + 1) t) y) ≠ ⊤ ∧
          ((condRK (soiAvgTavg p_avg pLen pPadPair d t n α)
              (padBits (Nat.pair (n + 1) t) x) (padBits (Nat.pair (n + 1) t) y)).toNat : ℝ) ≤
            ((rk (soiAvgTavg p_avg pLen pPadPair d t n α)
              (encPair encBits encBits
                (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y))).toNat : ℝ) -
              ((rk (soiAvgTavg p_avg pLen pPadPair d t n α)
                (padBits (Nat.pair (n + 1) t) y)).toNat : ℝ) +
              Real.logb 2 ((soiAvgTavg p_avg pLen pPadPair d t n α : ℕ) : ℝ))) := by
  set M := Nat.pair (n + 1) t
  set x' := padBits M x
  set y' := padBits M y
  set z' := encPair encBits encBits (x', y')
  set Ta := soiAvgTavg p_avg pLen pPadPair d t n α
  set B := soiAvgBound cLen t n
  have hne_xy : condRK Ta x' y' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) h_xy
  have hne_z : rk Ta z' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) h_z
  have hne_y : rk Ta y' ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top B) h_y
  set a₀ := (condRK Ta x' y').toNat
  set p₀ := (rk Ta z').toNat
  set b₀ := (rk Ta y').toNat
  have ha₀_le : a₀ ≤ B := by rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_xy]; exact h_xy
  have hp₀_le : p₀ ≤ B := by rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_z]; exact h_z
  have hb₀_le : b₀ ≤ B := by rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_y]; exact h_y
  have hTa_pos : (0 : ℝ) < (Ta : ℝ) := by exact_mod_cast (by omega : 0 < Ta)
  have hineq_iff :
      ((a₀ : ℝ) ≤ (p₀ : ℝ) - (b₀ : ℝ) + Real.logb 2 (Ta : ℝ)) ↔ 2 ^ (a₀ + b₀) ≤ 2 ^ p₀ * Ta := by
    have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ p₀ * (Ta : ℝ) := by positivity
    have hrpow_iff : ((2 : ℝ) ^ (a₀ + b₀) : ℝ) ≤ (2 : ℝ) ^ p₀ * (Ta : ℝ) ↔
        2 ^ (a₀ + b₀) ≤ 2 ^ p₀ * Ta := by exact_mod_cast Iff.rfl
    rw [← hrpow_iff]
    constructor
    · intro h
      have hlog : ((a₀ + b₀ : ℕ) : ℝ) ≤
          Real.logb 2 ((2 : ℝ) ^ p₀ * (Ta : ℝ)) := by
        rw [Real.logb_mul (by positivity) hTa_pos.ne', Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one]
        push_cast; linarith
      calc ((2 : ℝ) ^ (a₀ + b₀) : ℝ)
          = (2 : ℝ) ^ ((a₀ + b₀ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 : ℝ) ^ Real.logb 2 ((2 : ℝ) ^ p₀ * (Ta : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
        _ = (2 : ℝ) ^ p₀ * (Ta : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hmul_pos
    · intro h
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
      rw [Real.logb_pow, Real.logb_mul (by positivity) hTa_pos.ne',
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, mul_one] at hlog
      push_cast at hlog
      linarith
  have hbool_iff :
      soiAvgBad p_avg pLen pPadPair cLen d t n α x y s = true ↔
        ¬ (2 ^ (a₀ + b₀) ≤ 2 ^ p₀ * Ta) := by
    unfold soiAvgBad soiAvgBadInner soiAvgBadA soiAvgBadB
    rw [List.any_eq_true]
    constructor
    · rintro ⟨p, _, hp⟩
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hp_cond : rk Ta z' ≤ (p : ℕ∞) := (condRKLeBool_eq_true_iff Ta z' [] p).mp hp.1
      have hp_ge : p₀ ≤ p := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_z]; exact hp_cond
      intro hnat
      have hnot_any : ((List.range (B + 1)).any fun a_val =>
          condRKLeBool Ta x' y' a_val &&
            ((List.range (B + 1)).any fun b_val =>
              condRKLeBool Ta y' [] b_val && decide (2 ^ (a_val + b_val) ≤ 2 ^ p * Ta))) =
                true := by
        rw [List.any_eq_true]
        refine ⟨a₀, List.mem_range.mpr (by omega), ?_⟩
        rw [Bool.and_eq_true, condRKLeBool_eq_true_iff, ENat.natCast_toNat hne_xy]
        refine ⟨le_rfl, ?_⟩
        rw [List.any_eq_true]
        refine ⟨b₀, List.mem_range.mpr (by omega), ?_⟩
        rw [Bool.and_eq_true, condRKLeBool_eq_true_iff]
        refine ⟨by change rk Ta y' ≤ (b₀ : ℕ∞); rw [ENat.natCast_toNat hne_y], ?_⟩
        rw [decide_eq_true_eq]
        exact hnat.trans (Nat.mul_le_mul_right Ta (Nat.pow_le_pow_right (by omega) hp_ge))
      rw [hp.2] at hnot_any
      exact Bool.false_ne_true hnot_any
    · intro hnot
      refine ⟨p₀, List.mem_range.mpr (by omega), ?_⟩
      rw [Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨(condRKLeBool_eq_true_iff Ta z' [] p₀).mpr (by
          change rk Ta z' ≤ (p₀ : ℕ∞); rw [ENat.natCast_toNat hne_z]), ?_⟩
      by_contra htrue
      have htrue' : ((List.range (B + 1)).any fun a_val =>
          condRKLeBool Ta x' y' a_val &&
            ((List.range (B + 1)).any fun b_val =>
              condRKLeBool Ta y' [] b_val && decide (2 ^ (a_val + b_val) ≤ 2 ^ p₀ * Ta))) =
                true := by
        simpa [Bool.not_eq_true] using htrue
      rw [List.any_eq_true] at htrue'
      rcases htrue' with ⟨a_val, _, ha⟩
      rw [Bool.and_eq_true, condRKLeBool_eq_true_iff] at ha
      rw [List.any_eq_true] at ha
      rcases ha.2 with ⟨b_val, _, hb⟩
      rw [Bool.and_eq_true, condRKLeBool_eq_true_iff, decide_eq_true_eq] at hb
      have ha_ge : a₀ ≤ a_val := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_xy]; exact ha.1
      have hb_ge : b₀ ≤ b_val := by
        rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne_y]; exact hb.1
      exact hnot (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hb.2)
  rw [hbool_iff]
  constructor
  · intro hnot hgood
    exact hnot (hineq_iff.mp hgood.2.2.2)
  · intro hnot
    exact fun hnat => hnot ⟨hne_xy, hne_z, hne_y, hineq_iff.mpr hnat⟩

private lemma soiAvg_pkDistQ_len_bounds (p_avg pLen pPadPair : Polynomial ℕ)
    (hpLen_mono : Monotone pLen.eval) (cLen d : ℕ)
    (hLen_spec : ∀ x y : List Bool, ∀ t : ℕ, pLen.eval (x.length + y.length) ≤ t →
      condRKAt 1 t x y ≤ (x.length + cLen : ℕ))
    (t n α : ℕ) (x y : List Bool) (hx : x.length = n) (hy : y.length = n) (_hnt : n ≤ t) :
    let M := Nat.pair (n + 1) t
    let x' := padBits M x
    let y' := padBits M y
    let z' := encPair encBits encBits (x', y')
    let Ta := soiAvgTavg p_avg pLen pPadPair d t n α
    let B := soiAvgBound cLen t n
    condRK Ta x' y' ≤ (B : ℕ∞) ∧ rk Ta z' ≤ (B : ℕ∞) ∧ rk Ta y' ≤ (B : ℕ∞) := by
  intro M x' y' z' Ta B
  have hMn : n ≤ M := Nat.le_trans (by omega : n ≤ n + 1) (Nat.left_le_pair (n + 1) t)
  have hx' : x'.length = M := length_padBits (by omega : x.length ≤ M)
  have hy' : y'.length = M := length_padBits (by omega : y.length ≤ M)
  have hz' : z'.length = 3 * M + 1 := by
    simp [z', encPair_apply, length_frame, hx', hy']; omega
  have hTa_ge : pLen.eval (6 * M + 10) ≤ Ta := by
    dsimp only [Ta, soiAvgTavg]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hxy : condRK Ta x' y' ≤ (B : ℕ∞) := by
    have ht1 : pLen.eval (x'.length + y'.length) ≤ Ta :=
      (hpLen_mono (by omega : x'.length + y'.length ≤ 6 * M + 10)).trans hTa_ge
    calc condRK Ta x' y' ≤ condRKAt 1 Ta x' y' := condRKAt_mono_lam (by norm_num) _ _ _
      _ ≤ (x'.length + cLen : ℕ) := hLen_spec x' y' Ta ht1
      _ ≤ (B : ℕ∞) := by exact_mod_cast (by dsimp only [B, soiAvgBound]; omega)
  have hz : rk Ta z' ≤ (B : ℕ∞) := by
    have ht2 : pLen.eval (z'.length + ([] : List Bool).length) ≤ Ta :=
      (hpLen_mono (by simp [hz']; omega)).trans hTa_ge
    calc rk Ta z' ≤ condRKAt 1 Ta z' [] := condRKAt_mono_lam (by norm_num) _ _ _
      _ ≤ (z'.length + cLen : ℕ) := hLen_spec z' [] Ta ht2
      _ ≤ (B : ℕ∞) := by
          exact_mod_cast (by
            dsimp only [B, soiAvgBound]
            rw [hz'])
  have hy_rk : rk Ta y' ≤ (B : ℕ∞) := by
    have ht3 : pLen.eval (y'.length + ([] : List Bool).length) ≤ Ta :=
      (hpLen_mono (by simp [hy']; omega)).trans hTa_ge
    calc rk Ta y' ≤ condRKAt 1 Ta y' [] := condRKAt_mono_lam (by norm_num) _ _ _
      _ ≤ (y'.length + cLen : ℕ) := hLen_spec y' [] Ta ht3
      _ ≤ (B : ℕ∞) := by exact_mod_cast (by dsimp only [B, soiAvgBound]; omega)
  exact ⟨hxy, hz, hy_rk⟩

private lemma soiAvg_pkDistQ_bound (p_avg pLen pPadPair : Polynomial ℕ)
    (hpLen_mono : Monotone pLen.eval) (cLen d : ℕ)
    (hp_avg_ge : ∀ m, 2 ≤ p_avg.eval m)
    (hLen_spec : ∀ x y : List Bool, ∀ t : ℕ, pLen.eval (x.length + y.length) ≤ t →
      condRKAt 1 t x y ≤ (x.length + cLen : ℕ))
    (hp_avg_spec : ∀ n k t : ℕ, p_avg.eval (n + k) ≤ t →
      1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
        (((pkDistQ n).map fun xy =>
          decide (condRK t xy.1 xy.2 ≠ ⊤ ∧
            rk t (encPair encBits encBits xy) ≠ ⊤ ∧
            rk t xy.2 ≠ ⊤ ∧
            ((condRK t xy.1 xy.2).toNat : ℝ) ≤
              ((rk t (encPair encBits encBits xy)).toNat : ℝ) -
                ((rk t xy.2).toNat : ℝ) + Real.logb 2 (t : ℝ))) true).toReal)
    (t n α : ℕ) (hα : α < n) (hnt : n ≤ t) :
    ∑ xy : BitString n × BitString n,
      (@ite ℝ (∃ s, soiAvgBad p_avg pLen pPadPair cLen d t n α
          (List.ofFn xy.1) (List.ofFn xy.2) s = true)
        (Classical.propDecidable _)
        ((pkDistQ (Nat.pair (n + 1) t)
          (padBits (Nat.pair (n + 1) t) (List.ofFn xy.1),
           padBits (Nat.pair (n + 1) t) (List.ofFn xy.2))).toReal *
          (soiAvgKParam d α t : ℝ))
        0) ≤ 1 := by
  classical
  have _ := hα
  set kParam := soiAvgKParam d α t
  set Ta := soiAvgTavg p_avg pLen pPadPair d t n α
  set M := Nat.pair (n + 1) t
  have hkParam_pos : 0 < kParam := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hTa_ge : p_avg.eval (M + (kParam - 1)) ≤ Ta := by
    dsimp only [Ta, soiAvgTavg]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have havg := hp_avg_spec M (kParam - 1) Ta hTa_ge
  have hk_eq : kParam - 1 + 1 = kParam := Nat.sub_add_cancel hkParam_pos
  have hTa2 : 2 ≤ Ta := (hp_avg_ge (M + (kParam - 1))).trans hTa_ge
  let goodSoI : List Bool × List Bool → Prop := fun xy =>
    condRK Ta xy.1 xy.2 ≠ ⊤ ∧
    rk Ta (encPair encBits encBits xy) ≠ ⊤ ∧
    rk Ta xy.2 ≠ ⊤ ∧
    ((condRK Ta xy.1 xy.2).toNat : ℝ) ≤
      ((rk Ta (encPair encBits encBits xy)).toNat : ℝ) -
        ((rk Ta xy.2).toNat : ℝ) + Real.logb 2 (Ta : ℝ)
  have hfail_le : (((pkDistQ M).map fun xy => decide (¬ goodSoI xy)) true).toReal ≤
      1 / (kParam : ℝ) := by
    have hcomp := Probability.PMF.map_not_true (pkDistQ M) (fun xy => decide (goodSoI xy))
    have hmap : ((pkDistQ M).map fun xy => decide (¬ goodSoI xy)) =
        ((pkDistQ M).map fun xy => !decide (goodSoI xy)) := by
      refine congrArg (fun f => (pkDistQ M).map f) (funext fun xy => ?_)
      by_cases h : goodSoI xy <;> simp [h]
    rw [hmap, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    have h1r : ((kParam - 1 + 1 : ℕ) : ℝ) = (kParam : ℝ) := by exact_mod_cast hk_eq
    rw [h1r] at havg
    linarith only [havg]
  let padBS : BitString n × BitString n → List Bool × List Bool := fun xy =>
    (padBits M (List.ofFn xy.1), padBits M (List.ofFn xy.2))
  have hinj : Function.Injective padBS := by
    intro a b hab
    have h1 := congrArg (fun p : List Bool × List Bool => p.1.take n) hab
    have h2 := congrArg (fun p : List Bool × List Bool => p.2.take n) hab
    dsimp only [padBS] at h1 h2
    simp only [padBits_eq, List.take_append_of_le_length, List.length_ofFn, le_refl] at h1 h2
    ext i
    · have := congrArg (fun l : List Bool => l[i]?) h1
      simpa using this
    · have := congrArg (fun l : List Bool => l[i]?) h2
      simpa using this
  have hterm_le : ∀ xy : BitString n × BitString n,
      (if ∃ s, soiAvgBad p_avg pLen pPadPair cLen d t n α
          (List.ofFn xy.1) (List.ofFn xy.2) s = true then
        (pkDistQ M (padBS xy)).toReal * (kParam : ℝ)
      else 0) ≤
      (if ¬ goodSoI (padBS xy) then (pkDistQ M (padBS xy)).toReal else 0) * (kParam : ℝ) := by
    intro xy
    by_cases hbad : ∃ s, soiAvgBad p_avg pLen pPadPair cLen d t n α
        (List.ofFn xy.1) (List.ofFn xy.2) s = true
    · have hnot : ¬ goodSoI (padBS xy) := by
        rcases hbad with ⟨s, hs⟩
        have hlen := soiAvg_pkDistQ_len_bounds p_avg pLen pPadPair hpLen_mono cLen d hLen_spec
          t n α (List.ofFn xy.1) (List.ofFn xy.2) (by simp) (by simp) hnt
        exact (soiAvgBad_iff p_avg pLen pPadPair cLen d t n α
          (List.ofFn xy.1) (List.ofFn xy.2) hTa2 hlen.1 hlen.2.1 hlen.2.2 s).mp hs
      simp [hbad, hnot]
    · simp only [hbad, ↓reduceIte]
      split_ifs <;> positivity
  have hsum_le : ∑ xy : BitString n × BitString n,
      (if ∃ s, soiAvgBad p_avg pLen pPadPair cLen d t n α
          (List.ofFn xy.1) (List.ofFn xy.2) s = true then
        (pkDistQ M (padBS xy)).toReal * (kParam : ℝ)
      else 0) ≤
      (∑ xy : BitString n × BitString n,
        (if ¬ goodSoI (padBS xy) then (pkDistQ M (padBS xy)).toReal else 0)) *
        (kParam : ℝ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun xy _ => hterm_le xy
  have hsum_prob : ∑ xy : BitString n × BitString n,
      (if ¬ goodSoI (padBS xy) then (pkDistQ M (padBS xy)).toReal else 0) ≤
      (((pkDistQ M).map fun xy => decide (¬ goodSoI xy)) true).toReal := by
    let g : List Bool × List Bool → ℝ := fun z =>
      if ¬ goodSoI z then (pkDistQ M z).toReal else 0
    have htsum_eq : (((pkDistQ M).map fun xy => decide (¬ goodSoI xy)) true).toReal =
      ∑' z, g z := by
      rw [PMF.map_apply,
        ENNReal.tsum_toReal_eq (fun z => by
          split_ifs <;> first | exact PMF.apply_ne_top _ _ | exact ENNReal.zero_ne_top)]
      refine tsum_congr fun z => ?_
      by_cases hz : goodSoI z <;> simp [g, hz]
    have hsumm : Summable g :=
      Summable.of_nonneg_of_le (fun z => by dsimp [g]; split_ifs <;> positivity)
      (fun z => by dsimp [g]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (Cslib.Probability.PMF.summable_toReal (pkDistQ M))
    rw [htsum_eq]
    have hinj_sum : ∑ xy ∈ Finset.univ, g (padBS xy) =
        ∑ z ∈ Finset.univ.image padBS, g z := by
      symm
      exact Finset.sum_image fun a _ b _ hab => hinj hab
    refine le_trans (le_of_eq hinj_sum) (hsumm.sum_le_tsum _ fun z _ => by
      dsimp [g]; split_ifs <;> positivity)
  have hk_pos_r : (0 : ℝ) < (kParam : ℝ) := by positivity
  calc ∑ xy : BitString n × BitString n,
        (if ∃ s, soiAvgBad p_avg pLen pPadPair cLen d t n α
            (List.ofFn xy.1) (List.ofFn xy.2) s = true then
          (pkDistQ M (padBS xy)).toReal * (kParam : ℝ)
        else 0)
      ≤ (∑ xy : BitString n × BitString n,
          (if ¬ goodSoI (padBS xy) then (pkDistQ M (padBS xy)).toReal else 0)) *
          (kParam : ℝ) := hsum_le
    _ ≤ (((pkDistQ M).map fun xy => decide (¬ goodSoI xy)) true).toReal * (kParam : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_prob hk_pos_r.le
    _ ≤ (1 / (kParam : ℝ)) * (kParam : ℝ) := mul_le_mul_of_nonneg_right hfail_le hk_pos_r.le
    _ = 1 := one_div_mul_cancel hk_pos_r.ne'

private lemma real_clog_succ_le_logb_add_two_soi (m : ℕ) :
    ((Nat.clog 2 (m + 2) + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((m + 2 : ℕ) : ℝ) + 2 := by
  have hclog_pos : 1 ≤ Nat.clog 2 (m + 2) := by
    by_contra h0
    have hcz : Nat.clog 2 (m + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (m + 2)
    rw [hcz, pow_zero] at hle
    omega
  have hlt : 2 ^ (Nat.clog 2 (m + 2) - 1) < m + 2 := by
    by_contra hge
    push Not at hge
    have h1 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hge
    omega
  have hltr : ((2 : ℝ) ^ (Nat.clog 2 (m + 2) - 1)) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hlt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltr
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Nat.cast_sub hclog_pos, Nat.cast_one] at hlog
  push_cast at hlog ⊢
  linarith

private lemma soiAvg_bad_contra {checkBad : ℕ → ℕ → ℕ → List Bool → List Bool → ℕ → Bool}
    (d C_S c₁ : ℕ) (hd9 : d = 9) (hCS_pos : 1 ≤ C_S)
    (hCS : ∀ t n, n ≤ t → dyadicSize (pkBound (Nat.pair (n + 1) t)) ≤ C_S * (t + 2))
    (hc₁ : ∀ t n α x y s, α < n → n ≤ t → x.length = n → y.length = n →
      checkBad t n α x y s = true →
      0 < (pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal →
      ((kPlain (encPair encBits encBits (x, y))).toNat : ℝ) ≤
        -Real.logb 2 ((pkDistQ (Nat.pair (n + 1) t)
          (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal) -
          Real.logb 2 (soiAvgKParam d α t : ℝ) + 6 * Real.logb 2 ((t + 2 : ℕ) : ℝ) + c₁)
    {n t α : ℕ} {x y : List Bool} (hα : α < n) (hnt : n ≤ t)
    (htcut : 2 ^ (c₁ + Nat.clog 2 C_S + 2) < t)
    (hx : x.length = n) (hy : y.length = n)
    (hcd : compDepth t (encPair encBits encBits (x, y)) ≤ α) :
    checkBad t n α x y 0 = false := by
  subst hd9
  set M := Nat.pair (n + 1) t
  set z := encPair encBits encBits (x, y)
  set x' := padBits M x
  set y' := padBits M y
  have hz_len : z.length = 3 * n + 1 := by
    simp [z, encPair_apply, length_frame, hx, hy]; omega
  have hk_z_le : (kPlain z).toNat ≤ 3 * n + 1 + pkKPlainLenConst := by
    have h1 := kPlain_le_length_add_pkConst z
    have hne := kPlain_ne_top z
    rw [← hz_len, ← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact h1
  have hpk_ne : pkAt t z ≠ ⊤ := by
    intro htop
    rw [compDepth_eq] at hcd
    rw [htop] at hcd
    have hk_ne := kPlain_ne_top z
    have hsub : (⊤ : ℕ∞) - kPlain z = ⊤ := by
      rcases ENat.ne_top_iff_exists.mp hk_ne with ⟨m, hm⟩
      rw [← hm]; simp
    rw [hsub] at hcd
    simp at hcd
  have hpk_le : (pkAt t z).toNat ≤ (kPlain z).toNat + α := by
    have h1 : pkAt t z ≤ kPlain z + (α : ℕ∞) := by
      rw [compDepth_eq] at hcd
      exact tsub_le_iff_left.mp hcd |>.trans (by rw [add_comm])
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hpk_ne,
      ENat.natCast_toNat (kPlain_ne_top z)]
    exact h1
  have hpk_bd : (pkAt t z).toNat ≤ pkBound M := by rw [pkBound_spec]; omega
  have hq_lb := pkDistQ_ge_two_pow_neg_pkAt hx hy hpk_bd (by rw [ENat.natCast_toNat hpk_ne])
  have hSpos : (0 : ℝ) < (dyadicSize (pkBound M) : ℝ) := by exact_mod_cast dyadicSize_pos _
  have hq_pos : 0 < (pkDistQ M (x', y')).toReal := by
    have h1 : 0 < (2 : ℝ) / 3 * (1 / (dyadicSize (pkBound M) : ℝ)) *
        (1 / (2 : ℝ) ^ (pkAt t z).toNat) := by positivity
    exact lt_of_lt_of_le h1 hq_lb
  by_contra htrue
  simp only [Bool.not_eq_false] at htrue
  have hk_bad := hc₁ t n α x y 0 hα hnt hx hy htrue hq_pos
  have hneg_q : -Real.logb 2 (pkDistQ M (x', y')).toReal ≤
      ((pkAt t z).toNat : ℝ) + Real.logb 2 (dyadicSize (pkBound M) : ℝ) + 1 := by
    have h23 : (2 : ℝ) / 3 * (1 / (dyadicSize (pkBound M) : ℝ)) *
        (1 / (2 : ℝ) ^ (pkAt t z).toNat) =
        (2 : ℝ) / 3 / ((dyadicSize (pkBound M) : ℝ) * (2 : ℝ) ^ (pkAt t z).toNat) := by ring
    have hpos_lhs : 0 < (2 : ℝ) / 3 * (1 / (dyadicSize (pkBound M) : ℝ)) *
        (1 / (2 : ℝ) ^ (pkAt t z).toNat) := by positivity
    have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_lhs hq_lb
    rw [h23, Real.logb_div (by norm_num) (by positivity),
      Real.logb_mul hSpos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog1
    have hlog32 : -Real.logb 2 (2 / 3 : ℝ) ≤ 1 := by
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
      have h1 : Real.logb 2 3 ≤ 2 := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
          (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      linarith
    linarith
  have hlog_w : Real.logb 2 (soiAvgKParam 9 α t : ℝ) =
      (α : ℝ) + (9 : ℝ) * Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
    dsimp only [soiAvgKParam]
    have h1 : ((2 ^ α * (t + 2) ^ 9 : ℕ) : ℝ) = (2 : ℝ) ^ α * ((t + 2 : ℕ) : ℝ) ^ 9 := by
      push_cast; ring
    rw [h1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hlog_S : Real.logb 2 (dyadicSize (pkBound M) : ℝ) ≤
      Real.logb 2 (C_S : ℝ) + Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
    have h1 : (dyadicSize (pkBound M) : ℝ) ≤ (C_S : ℝ) * ((t + 2 : ℕ) : ℝ) := by
      exact_mod_cast hCS t n hnt
    have hCS_r : (0 : ℝ) < (C_S : ℝ) := by exact_mod_cast hCS_pos
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hSpos h1
    rwa [Real.logb_mul hCS_r.ne' (by positivity)] at h2
  have hlog_CS : Real.logb 2 (C_S : ℝ) ≤ (Nat.clog 2 C_S : ℝ) := by
    have h1 : (C_S : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 C_S := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) C_S
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hCS_pos) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hlog_t_big : ((c₁ + Nat.clog 2 C_S + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ^ (c₁ + Nat.clog 2 C_S + 2) ≤ ((t + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (c₁ + Nat.clog 2 C_S + 2) ≤ t + 2)
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have hpk_r : ((pkAt t z).toNat : ℝ) ≤ ((kPlain z).toNat : ℝ) + (α : ℝ) := by exact_mod_cast hpk_le
  push_cast at hk_bad hneg_q hlog_w hlog_S hlog_t_big
  linarith

private lemma soiAvg_Ta_bound (p_avg pLen pPadPair : Polynomial ℕ)
    (c_avg d_avg c_len d_len c_pp d_pp : ℕ)
    (hp_avg_bd : ∀ a, p_avg.eval a ≤ c_avg * ((encUnary a).length + 1) ^ d_avg)
    (hp_len_bd : ∀ a, pLen.eval a ≤ c_len * ((encUnary a).length + 1) ^ d_len)
    (hp_pp_bd : ∀ a, pPadPair.eval a ≤ c_pp * ((encUnary a).length + 1) ^ d_pp)
    {n t α : ℕ} (hα : α < n) (hnt : n ≤ t) :
    let B := 2 ^ α * (t + 2)
    let M := Nat.pair (n + 1) t
    let c_Ta := max (c_avg + 10 * d_avg + 2) (max (c_len + 9 * d_len + 5) (c_pp + 6 * d_pp + 2)) + 2
    soiAvgTavg p_avg pLen pPadPair 9 t n α ≤ B ^ c_Ta ∧
      soiAvgTavg p_avg pLen pPadPair 9 t n α + M + 2 ≤ B ^ (c_Ta + 1) ∧
      M + 2 ≤ B ^ 5 ∧ t + M + 2 ≤ B ^ 6 := by
  intro B M c_Ta
  have hbase_ge : 2 ≤ B :=
    le_trans (by omega : 2 ≤ t + 2) (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have hB_pos : 0 < B := by omega
  have ht_le_B : t + 2 ≤ B := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hM_le : M ≤ 4 * (t + 2) ^ 2 := by
    have h1 : M ≤ (n + 1 + t + 1) ^ 2 := by dsimp only [M, Nat.pair]; split_ifs <;> nlinarith
    have h2 : n + 1 + t + 1 ≤ 2 * (t + 2) := by omega
    calc M ≤ (2 * (t + 2)) ^ 2 := h1.trans (Nat.pow_le_pow_left h2 2)
      _ = 4 * (t + 2) ^ 2 := by ring
  have hM5 : M + 2 ≤ B ^ 5 := by
    have ht2 : (t + 2) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left ht_le_B 2
    have h8 : 8 ≤ B ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hbase_ge 3)
    calc M + 2 ≤ 4 * (t + 2) ^ 2 + 2 := Nat.add_le_add_right hM_le 2
      _ ≤ 8 * (t + 2) ^ 2 := by nlinarith
      _ ≤ B ^ 3 * B ^ 2 := Nat.mul_le_mul h8 ht2
      _ = B ^ 5 := by ring
  have hk_le : soiAvgKParam 9 α t ≤ B ^ 9 := by
    dsimp only [soiAvgKParam, B]; rw [Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 9 ≠ 0) _)
  have hk_pos : 0 < soiAvgKParam 9 α t := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have harg1 : M + (soiAvgKParam 9 α t - 1) + 1 ≤ B ^ 10 := by
    rw [show M + (soiAvgKParam 9 α t - 1) + 1 = M + soiAvgKParam 9 α t by omega]
    have hM9 : M ≤ B ^ 9 := (Nat.le_add_right M 2).trans
      (hM5.trans (Nat.pow_le_pow_right hB_pos (by decide)))
    calc M + soiAvgKParam 9 α t ≤ B ^ 9 + B ^ 9 := Nat.add_le_add hM9 hk_le
      _ = 2 * B ^ 9 := by ring
      _ ≤ B * B ^ 9 := Nat.mul_le_mul_right _ hbase_ge
      _ = B ^ 10 := by ring
  have hpart1 : p_avg.eval (M + (soiAvgKParam 9 α t - 1)) ≤ B ^ (c_avg + 10 * d_avg) := by
    have h1 := hp_avg_bd (M + (soiAvgKParam 9 α t - 1))
    have henc : (encUnary (M + (soiAvgKParam 9 α t - 1))).length + 1 =
        M + (soiAvgKParam 9 α t - 1) + 1 := by simp [encUnary_apply]
    rw [henc] at h1
    have hpow : (M + (soiAvgKParam 9 α t - 1) + 1) ^ d_avg ≤ B ^ (10 * d_avg) := by
      simpa [← pow_mul, mul_comm 10 d_avg] using Nat.pow_le_pow_left harg1 d_avg
    have hca : c_avg ≤ B ^ c_avg :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
    exact h1.trans ((Nat.mul_le_mul hca hpow).trans_eq (pow_add _ _ _).symm)
  have harg2 : 6 * M + 10 + 1 ≤ B ^ 9 := by
    have h16 : 16 ≤ B ^ 4 := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left hbase_ge 4)
    calc 6 * M + 10 + 1 ≤ 16 * (M + 2) := by omega
      _ ≤ B ^ 4 * B ^ 5 := Nat.mul_le_mul h16 hM5
      _ = B ^ 9 := by ring
  have hpart2 : pLen.eval (6 * M + 10) ≤ B ^ (c_len + 9 * d_len) := by
    have h1 := hp_len_bd (6 * M + 10)
    have henc : (encUnary (6 * M + 10)).length + 1 = 6 * M + 10 + 1 := by simp [encUnary_apply]
    rw [henc] at h1
    have hpow : (6 * M + 10 + 1) ^ d_len ≤ B ^ (9 * d_len) := by
      simpa [← pow_mul, mul_comm 9 d_len] using Nat.pow_le_pow_left harg2 d_len
    have hcl : c_len ≤ B ^ c_len :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
    exact h1.trans ((Nat.mul_le_mul hcl hpow).trans_eq (pow_add _ _ _).symm)
  have htM_le : t + M + 2 ≤ B ^ 6 := by
    have h1 : t + (M + 2) ≤ B + B ^ 5 := Nat.add_le_add (by omega) hM5
    have hB15 : B ≤ B ^ 5 := by
      simpa using Nat.pow_le_pow_right hB_pos (by decide : 1 ≤ 5)
    calc t + M + 2 = t + (M + 2) := Nat.add_assoc _ _ _
      _ ≤ B ^ 5 + B ^ 5 := h1.trans (Nat.add_le_add_right hB15 _)
      _ = 2 * B ^ 5 := by ring
      _ ≤ B * B ^ 5 := Nat.mul_le_mul_right _ hbase_ge
      _ = B ^ 6 := by ring
  have hpart3 : pPadPair.eval (t + M) ≤ B ^ (c_pp + 6 * d_pp) := by
    have h1 := hp_pp_bd (t + M)
    have henc : (encUnary (t + M)).length + 1 = t + M + 1 := by simp [encUnary_apply]
    rw [henc] at h1
    have hpow : (t + M + 1) ^ d_pp ≤ B ^ (6 * d_pp) := by
      simpa [← pow_mul, mul_comm 6 d_pp] using
        Nat.pow_le_pow_left ((by omega : t + M + 1 ≤ t + M + 2).trans htM_le) d_pp
    have hcp : c_pp ≤ B ^ c_pp :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
    exact h1.trans ((Nat.mul_le_mul hcp hpow).trans_eq (pow_add _ _ _).symm)
  have hTa_bd : soiAvgTavg p_avg pLen pPadPair 9 t n α ≤ B ^ c_Ta := by
    have he1 : c_avg + 10 * d_avg ≤ c_Ta - 2 := by dsimp [c_Ta]; omega
    have he2 : c_len + 9 * d_len ≤ c_Ta - 2 := by dsimp [c_Ta]; omega
    have he3 : c_pp + 6 * d_pp ≤ c_Ta - 2 := by dsimp [c_Ta]; omega
    have h4 : 4 ≤ B ^ 2 := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hbase_ge 2)
    calc soiAvgTavg p_avg pLen pPadPair 9 t n α
        = p_avg.eval (M + (soiAvgKParam 9 α t - 1)) +
            pLen.eval (6 * M + 10) + pPadPair.eval (t + M) := rfl
      _ ≤ B ^ (c_Ta - 2) + B ^ (c_Ta - 2) + B ^ (c_Ta - 2) :=
          Nat.add_le_add (Nat.add_le_add
            (hpart1.trans (Nat.pow_le_pow_right hB_pos he1))
            (hpart2.trans (Nat.pow_le_pow_right hB_pos he2)))
            (hpart3.trans (Nat.pow_le_pow_right hB_pos he3))
      _ ≤ 4 * B ^ (c_Ta - 2) := by omega
      _ ≤ B ^ 2 * B ^ (c_Ta - 2) := Nat.mul_le_mul_right _ h4
      _ = B ^ (2 + (c_Ta - 2)) := (pow_add _ _ _).symm
      _ = B ^ c_Ta := by congr 1; dsimp [c_Ta]; omega
  have hTaM_le : soiAvgTavg p_avg pLen pPadPair 9 t n α + M + 2 ≤ B ^ (c_Ta + 1) := by
    have h1 : M + 2 ≤ B ^ c_Ta := hM5.trans (Nat.pow_le_pow_right hB_pos (by dsimp [c_Ta]; omega))
    calc soiAvgTavg p_avg pLen pPadPair 9 t n α + M + 2
        = soiAvgTavg p_avg pLen pPadPair 9 t n α + (M + 2) := Nat.add_assoc _ _ _
      _ ≤ B ^ c_Ta + B ^ c_Ta := Nat.add_le_add hTa_bd h1
      _ = 2 * B ^ c_Ta := by ring
      _ ≤ B * B ^ c_Ta := Nat.mul_le_mul_right _ hbase_ge
      _ = B ^ (c_Ta + 1) := by ring
  exact ⟨hTa_bd, hTaM_le, hM5, htM_le⟩

/-! ### `l:soi-avg-to-worst` (`sec_SoI.tex:325`) and `l:soi-worst-to-avg` (`sec_SoI.tex:332`) -/

/-- **Lemma (`l:soi-avg-to-worst`, `sec_SoI.tex:325`)**:
Almost-everywhere average-case symmetry of information for `rK^t` implies almost-everywhere
worst-case symmetry of information for `rK^t` parameterized by computational depth. -/
theorem lemma_soiAvgToWorst (hAvg : AEAvgSoI) : AEWorstSoICD := by
  classical
  obtain ⟨p_avg, hp_avg_ge, hp_avg_spec⟩ := hAvg polySamplablePair_pkDistQ
  obtain ⟨pLen, cLen, hpLen_ge, hpLen_mono, hLen_spec⟩ := exists_condRKAt_le_length_add
  obtain ⟨pUnp, cUnp, hpUnp_ge, hpUnp_mono, hunp_spec⟩ := exists_condRKAt_unpadBits
  obtain ⟨pUnpY, cUnpY, hpUnpY_ge, hpUnpY_mono, hunpY_spec⟩ := exists_rk_unpadBits
  obtain ⟨pPadPair, cPadPair, hpPadPair_ge, hpPadPair_mono, hpadPair_spec⟩ :=
    exists_rk_pair_padBits
  let d : ℕ := 9
  let kParam := soiAvgKParam d
  let Tavg := soiAvgTavg p_avg pLen pPadPair d
  let checkBad := soiAvgBad p_avg pLen pPadPair cLen d
  let weight : ℕ → ℕ → ℕ → ℕ := fun t _ α => kParam α t
  have hweight_comp : Computable (fun a : (ℕ × ℕ) × ℕ => weight a.1.1 a.1.2 a.2) :=
    ((computable_soiAvgKParam d).comp (Computable.pair Computable.snd
      (Computable.fst.comp Computable.fst))).of_eq fun _ => rfl
  have hweight_pos : ∀ t n α, 0 < weight t n α := fun t n α =>
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hcheck_comp := computable_soiAvgBad p_avg pLen pPadPair cLen d
  have hcheck_mono : ∀ t n α x y s,
      checkBad t n α x y s = true → checkBad t n α x y (s + 1) = true :=
    fun _ _ _ _ _ _ h => h
  have hbound := soiAvg_pkDistQ_bound p_avg pLen pPadPair hpLen_mono cLen d hp_avg_ge hLen_spec
    hp_avg_spec
  obtain ⟨c₁, hc₁⟩ := exists_kPlain_le_neg_logb_pkDistQ_of_checkBad
    hweight_comp hweight_pos hcheck_comp hcheck_mono hbound
  have hc_S : ∃ C_S : ℕ, 1 ≤ C_S ∧ ∀ t n, n ≤ t →
      dyadicSize (pkBound (Nat.pair (n + 1) t)) ≤ C_S * (t + 2) := by
    refine ⟨8 * (pkKPlainLenConst + 8), by omega, fun t n hnt => ?_⟩
    have hpkb : pkBound (Nat.pair (n + 1) t) ≤ 4 * (t + 2) + pkKPlainLenConst + 3 := by
      rw [pkBound_spec]; omega
    have hdy : dyadicSize (pkBound (Nat.pair (n + 1) t)) ≤
        2 * pkBound (Nat.pair (n + 1) t) + 2 := by
      dsimp only [dyadicSize]
      rcases Nat.eq_zero_or_pos (pkBound (Nat.pair (n + 1) t)) with hz | hpos
      · simp [hz]
      · rw [pow_succ']
        have := Nat.pow_log_le_self 2 hpos.ne'
        omega
    calc dyadicSize (pkBound (Nat.pair (n + 1) t))
        ≤ 2 * (4 * (t + 2) + pkKPlainLenConst + 3) + 2 := by omega
      _ ≤ 8 * (pkKPlainLenConst + 8) * (t + 2) := by nlinarith
  obtain ⟨C_S, hCS_pos, hCS⟩ := hc_S
  let tCut : ℕ := 2 ^ (c₁ + Nat.clog 2 C_S + 2)
  obtain ⟨c_avg, d_avg, hp_avg_bd⟩ := (ComputableInPolyTime.unary_eval p_avg).polyBounded.exists_le
  obtain ⟨c_len, d_len, hp_len_bd⟩ := (ComputableInPolyTime.unary_eval pLen).polyBounded.exists_le
  obtain ⟨c_pp, d_pp, hp_pp_bd⟩ := (ComputableInPolyTime.unary_eval pPadPair).polyBounded.exists_le
  obtain ⟨c_unp, d_unp, hp_unp_bd⟩ := (ComputableInPolyTime.unary_eval pUnp).polyBounded.exists_le
  obtain ⟨c_unpY, d_unpY, hp_unpY_bd⟩ :=
    (ComputableInPolyTime.unary_eval pUnpY).polyBounded.exists_le
  let c_Ta : ℕ :=
    max (c_avg + 10 * d_avg + 2) (max (c_len + 9 * d_len + 5) (c_pp + 6 * d_pp + 2)) + 2
  let c_T1 : ℕ := c_unp + d_unp * (c_Ta + 2) + (c_Ta + 2)
  let c_T2 : ℕ := c_unpY + d_unpY * (c_Ta + 2) + (c_Ta + 2)
  let c_len_exp : ℕ := c_len + d_len + d_len + 2
  let c_small : ℕ := 2 * (tCut + cLen + 2)
  let c_out : ℕ := (cUnp + cUnpY) * (c_Ta + 2) + c_Ta + cPadPair * 7 + c_small + 1
  let c : ℕ := max 1 (max c_T1 (max c_T2 (max c_len_exp c_out)))
  have hc_pos : 0 < c := by omega
  have hc_T1_le : c_T1 ≤ c := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hc_T2_le : c_T2 ≤ c :=
    le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have hc_len_le : c_len_exp ≤ c :=
    le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hc_out_le : c_out ≤ c :=
    le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  refine ⟨c, hc_pos, fun n t α x y hnt hx hy hcd hrk_t_ne => ?_⟩
  let T : ℕ := (2 ^ α * (t + 2)) ^ c
  let B : ℕ := 2 ^ α * (t + 2)
  have hbase_ge : 2 ≤ B := by
    have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow
    have h2 : 2 ≤ t + 2 := by omega
    calc 2 = 1 * 2 := by ring
      _ ≤ 2 ^ α * (t + 2) := Nat.mul_le_mul h1 h2
  have hB_pos : 0 < B := by omega
  have hLen_small_le_T : pLen.eval (x.length + y.length) ≤ T := by
    have h1 := hp_len_bd (x.length + y.length)
    have h2 : (encUnary (x.length + y.length)).length + 1 = x.length + y.length + 1 := by
      simp [encUnary_apply]
    rw [h2] at h1
    have hxy_le : x.length + y.length + 1 ≤ 2 * (t + 2) := by omega
    have hcl : c_len ≤ B ^ c_len :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
    have hpow2 : (2 : ℕ) ^ d_len ≤ B ^ d_len := Nat.pow_le_pow_left hbase_ge _
    have hpowt : (t + 2) ^ d_len ≤ B ^ d_len :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)) _
    calc pLen.eval (x.length + y.length)
        ≤ c_len * (x.length + y.length + 1) ^ d_len := h1
      _ ≤ c_len * (2 * (t + 2)) ^ d_len :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy_le _)
      _ = c_len * (2 ^ d_len * (t + 2) ^ d_len) := by rw [Nat.mul_pow]
      _ ≤ B ^ c_len * (B ^ d_len * B ^ d_len) :=
          Nat.mul_le_mul hcl (Nat.mul_le_mul hpow2 hpowt)
      _ = B ^ (c_len + d_len + d_len) := by ring
      _ ≤ B ^ c := Nat.pow_le_pow_right hB_pos (by omega)
  by_cases hcond : α < n ∧ tCut < t
  · rcases hcond with ⟨hα_lt_n, htcut_lt⟩
    set M := Nat.pair (n + 1) t
    set z := encPair encBits encBits (x, y)
    set x' := padBits M x
    set y' := padBits M y
    set z' := encPair encBits encBits (x', y')
    have hno_bad : checkBad t n α x y 0 = false :=
      soiAvg_bad_contra d C_S c₁ rfl hCS_pos hCS hc₁ hα_lt_n hnt htcut_lt hx hy hcd
    have hlen_bds := soiAvg_pkDistQ_len_bounds p_avg pLen pPadPair hpLen_mono cLen d hLen_spec
      t n α x y hx hy hnt
    set Ta := Tavg t n α
    have hTa_ge_avg : p_avg.eval (M + (kParam α t - 1)) ≤ Ta := by
      dsimp only [Ta, Tavg, soiAvgTavg]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hTa2 : 2 ≤ Ta := (hp_avg_ge _).trans hTa_ge_avg
    have hgood : condRK Ta x' y' ≠ ⊤ ∧ rk Ta z' ≠ ⊤ ∧ rk Ta y' ≠ ⊤ ∧
        ((condRK Ta x' y').toNat : ℝ) ≤
          ((rk Ta z').toNat : ℝ) - ((rk Ta y').toNat : ℝ) + Real.logb 2 (Ta : ℝ) := by
      by_contra hnot
      have htrue := (soiAvgBad_iff p_avg pLen pPadPair cLen d t n α x y hTa2
        hlen_bds.1 hlen_bds.2.1 hlen_bds.2.2 0).mpr hnot
      exact absurd (htrue.symm.trans hno_bad) (by decide)
    have hTa_bds := soiAvg_Ta_bound p_avg pLen pPadPair c_avg d_avg c_len d_len c_pp d_pp
      hp_avg_bd hp_len_bd hp_pp_bd hα_lt_n hnt
    have hTa_bd : Ta ≤ B ^ c_Ta := hTa_bds.1
    have hTaM_le : Ta + M + 2 ≤ B ^ (c_Ta + 1) := hTa_bds.2.1
    have htM_le : t + M + 2 ≤ B ^ 6 := hTa_bds.2.2.2
    have hT_unp_le : pUnp.eval (Ta + M) ≤ T := by
      have h1 := hp_unp_bd (Ta + M)
      have henc : (encUnary (Ta + M)).length + 1 = Ta + M + 1 := by simp [encUnary_apply]
      rw [henc] at h1
      have harg : (Ta + M + 1) ^ d_unp ≤ B ^ (d_unp * (c_Ta + 2)) := by
        have hbase_le : Ta + M + 1 ≤ B ^ (c_Ta + 2) :=
          ((Nat.le_add_right (Ta + M + 1) 1).trans hTaM_le).trans
            (Nat.pow_le_pow_right hB_pos (by omega : c_Ta + 1 ≤ c_Ta + 2))
        simpa [← pow_mul, mul_comm d_unp _] using Nat.pow_le_pow_left hbase_le d_unp
      have hcu : c_unp ≤ B ^ c_unp :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
      have hc1 : c_unp + d_unp * (c_Ta + 2) ≤ c := (Nat.le_add_right _ _).trans hc_T1_le
      calc pUnp.eval (Ta + M)
          ≤ c_unp * (Ta + M + 1) ^ d_unp := h1
        _ ≤ B ^ c_unp * B ^ (d_unp * (c_Ta + 2)) := Nat.mul_le_mul hcu harg
        _ = B ^ (c_unp + d_unp * (c_Ta + 2)) := (pow_add _ _ _).symm
        _ ≤ B ^ c := Nat.pow_le_pow_right hB_pos hc1
    have hT_unpY_le : pUnpY.eval (Ta + M) ≤ T := by
      have h1 := hp_unpY_bd (Ta + M)
      have henc : (encUnary (Ta + M)).length + 1 = Ta + M + 1 := by simp [encUnary_apply]
      rw [henc] at h1
      have harg : (Ta + M + 1) ^ d_unpY ≤ B ^ (d_unpY * (c_Ta + 2)) := by
        have hbase_le : Ta + M + 1 ≤ B ^ (c_Ta + 2) :=
          ((Nat.le_add_right (Ta + M + 1) 1).trans hTaM_le).trans
            (Nat.pow_le_pow_right hB_pos (by omega : c_Ta + 1 ≤ c_Ta + 2))
        simpa [← pow_mul, mul_comm d_unpY _] using Nat.pow_le_pow_left hbase_le d_unpY
      have hcu : c_unpY ≤ B ^ c_unpY :=
        (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hbase_ge _)
      have hc2 : c_unpY + d_unpY * (c_Ta + 2) ≤ c := (Nat.le_add_right _ _).trans hc_T2_le
      calc pUnpY.eval (Ta + M)
          ≤ c_unpY * (Ta + M + 1) ^ d_unpY := h1
        _ ≤ B ^ c_unpY * B ^ (d_unpY * (c_Ta + 2)) := Nat.mul_le_mul hcu harg
        _ = B ^ (c_unpY + d_unpY * (c_Ta + 2)) := (pow_add _ _ _).symm
        _ ≤ B ^ c := Nat.pow_le_pow_right hB_pos hc2
    have hTa_pad_le : pPadPair.eval (t + M) ≤ Ta := by
      dsimp only [Ta, Tavg, soiAvgTavg]
      exact Nat.le_add_left _ _
    have hM_ge_n : n ≤ M := Nat.le_trans (by omega : n ≤ n + 1) (Nat.left_le_pair (n + 1) t)
    have hunp_rk := hunp_spec (2 / 3) Ta T M n x y (by norm_num) hx hM_ge_n (hy.symm ▸ hM_ge_n)
      hT_unp_le
    have hunpY_rk := hunpY_spec Ta T M n y hy hM_ge_n hT_unpY_le
    have hpadPair_rk := hpadPair_spec t Ta M x y (hx.symm ▸ hM_ge_n) (hy.symm ▸ hM_ge_n) hTa_pad_le
    have hcond_ne : condRK T x y ≠ ⊤ := by
      have hrhs_ne : condRK Ta x' y' + (cUnp * (Nat.clog 2 (Ta + M + 2) + 1) : ℕ) ≠ ⊤ :=
        WithTop.add_ne_top.mpr ⟨hgood.1, ENat.natCast_ne_top _⟩
      exact ne_top_of_le_ne_top hrhs_ne hunp_rk
    have hrk_y_ne : rk T y ≠ ⊤ := by
      have hrhs_ne : rk Ta y' + (cUnpY * (Nat.clog 2 (Ta + M + 2) + 1) : ℕ) ≠ ⊤ :=
        WithTop.add_ne_top.mpr ⟨hgood.2.2.1, ENat.natCast_ne_top _⟩
      exact ne_top_of_le_ne_top hrhs_ne hunpY_rk
    refine ⟨hcond_ne, hrk_y_ne, ?_⟩
    have hunp_nat : (condRK T x y).toNat ≤
        (condRK Ta x' y').toNat + cUnp * (Nat.clog 2 (Ta + M + 2) + 1) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hcond_ne,
        ENat.natCast_toNat hgood.1]
      exact hunp_rk
    have hunpY_nat : (rk T y).toNat ≤
        (rk Ta y').toNat + cUnpY * (Nat.clog 2 (Ta + M + 2) + 1) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hrk_y_ne,
        ENat.natCast_toNat hgood.2.2.1]
      exact hunpY_rk
    have hpadPair_nat : (rk Ta z').toNat ≤
        (rk t z).toNat + cPadPair * (Nat.clog 2 (t + M + 2) + 1) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hgood.2.1,
        ENat.natCast_toNat hrk_t_ne]
      exact hpadPair_rk
    let L_val : ℝ := Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1
    have hL_ge2 : 2 ≤ L_val := by
      have hlog1 : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) this
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hα_nn : (0 : ℝ) ≤ α := Nat.cast_nonneg α
      dsimp only [L_val]
      linarith only [hlog1, hα_nn]
    have hlog_base : Real.logb 2 ((B : ℕ) : ℝ) ≤ L_val := by
      have h1 : ((B : ℕ) : ℝ) = (2 : ℝ) ^ α * ((t + 2 : ℕ) : ℝ) := by
        dsimp only [B]; push_cast; ring
      rw [h1, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      dsimp only [L_val]
      linarith only []
    have hlog_TaM : Real.logb 2 ((Ta + M + 2 : ℕ) : ℝ) ≤ ((c_Ta + 1 : ℕ) : ℝ) * L_val := by
      have h1r : ((Ta + M + 2 : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) ^ (c_Ta + 1) := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hTaM_le
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1r
      rw [Real.logb_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg _))
    have hclog_TaM :
        ((Nat.clog 2 (Ta + M + 2) + 1 : ℕ) : ℝ) ≤ ((c_Ta + 2 : ℕ) : ℝ) * L_val := by
      have h1 := real_clog_succ_le_logb_add_two_soi (Ta + M)
      have h2 : (2 : ℝ) ≤ ((c_Ta + 2 : ℕ) : ℝ) * L_val - ((c_Ta + 1 : ℕ) : ℝ) * L_val := by
        have hsub : ((c_Ta + 2 : ℕ) : ℝ) * L_val - ((c_Ta + 1 : ℕ) : ℝ) * L_val = L_val := by
          push_cast; ring
        linarith only [hL_ge2, hsub]
      linarith only [h1, hlog_TaM, h2]
    have hlog_Ta : Real.logb 2 ((Ta : ℕ) : ℝ) ≤ (c_Ta : ℝ) * L_val := by
      have hpos : (0 : ℝ) < (Ta : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hTa2)
      have h1r : ((Ta : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) ^ c_Ta := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hTa_bd
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos h1r
      rw [Real.logb_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg c_Ta))
    have hlog_tM : Real.logb 2 ((t + M + 2 : ℕ) : ℝ) ≤ (6 : ℝ) * L_val := by
      have h1r : ((t + M + 2 : ℕ) : ℝ) ≤ ((B : ℕ) : ℝ) ^ 6 := by
        simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr htM_le
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1r
      rw [Real.logb_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hlog_base (by norm_num))
    have hclog_tM : ((Nat.clog 2 (t + M + 2) + 1 : ℕ) : ℝ) ≤ (7 : ℝ) * L_val := by
      have h1 := real_clog_succ_le_logb_add_two_soi (t + M)
      linarith only [h1, hlog_tM, hL_ge2]
    have hunp_r : ((condRK T x y).toNat : ℝ) ≤
        ((condRK Ta x' y').toNat : ℝ) + (cUnp : ℝ) * ((Nat.clog 2 (Ta + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hunp_nat
    have hunpY_r : ((rk T y).toNat : ℝ) ≤
        ((rk Ta y').toNat : ℝ) + (cUnpY : ℝ) * ((Nat.clog 2 (Ta + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hunpY_nat
    have hpadPair_r : ((rk Ta z').toNat : ℝ) ≤
        ((rk t z).toNat : ℝ) + (cPadPair : ℝ) * ((Nat.clog 2 (t + M + 2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hpadPair_nat
    have hterm_unp :
        ((cUnp : ℝ) + (cUnpY : ℝ)) * ((Nat.clog 2 (Ta + M + 2) + 1 : ℕ) : ℝ) ≤
          (((cUnp + cUnpY) * (c_Ta + 2) : ℕ) : ℝ) * L_val := by
      have h1 := mul_le_mul_of_nonneg_left hclog_TaM (by positivity : (0 : ℝ) ≤ (cUnp : ℝ) + cUnpY)
      have hcast : ((cUnp : ℝ) + (cUnpY : ℝ)) * ((c_Ta + 2 : ℕ) : ℝ) * L_val =
          (((cUnp + cUnpY) * (c_Ta + 2) : ℕ) : ℝ) * L_val := by push_cast; ring
      linarith only [h1, hcast]
    have hterm_pad :
        (cPadPair : ℝ) * ((Nat.clog 2 (t + M + 2) + 1 : ℕ) : ℝ) ≤
          ((cPadPair * 7 : ℕ) : ℝ) * L_val := by
      have h1 := mul_le_mul_of_nonneg_left hclog_tM (Nat.cast_nonneg cPadPair)
      have hcast : (cPadPair : ℝ) * ((7 : ℝ) * L_val) = ((cPadPair * 7 : ℕ) : ℝ) * L_val := by
        push_cast; ring
      linarith only [h1, hcast]
    have hc_sum_nat : (cUnp + cUnpY) * (c_Ta + 2) + c_Ta + cPadPair * 7 ≤ c := by
      refine le_trans ?_ hc_out_le
      exact (Nat.le_add_right _ c_small).trans (Nat.le_add_right _ 1)
    have hc_sum_le :
        (((cUnp + cUnpY) * (c_Ta + 2) : ℕ) : ℝ) * L_val + (c_Ta : ℝ) * L_val +
          ((cPadPair * 7 : ℕ) : ℝ) * L_val ≤ (c : ℝ) * L_val := by
      have h1 : ((((cUnp + cUnpY) * (c_Ta + 2) + c_Ta + cPadPair * 7 : ℕ) : ℝ)) * L_val ≤
          (c : ℝ) * L_val :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc_sum_nat) (by linarith only [hL_ge2])
      have hcast :
          ((((cUnp + cUnpY) * (c_Ta + 2) + c_Ta + cPadPair * 7 : ℕ) : ℝ)) =
            (((cUnp + cUnpY) * (c_Ta + 2) : ℕ) : ℝ) + (c_Ta : ℝ) +
              ((cPadPair * 7 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast] at h1
      linarith only [h1]
    have hTB : ((condRK (B ^ c) x y).toNat : ℝ) = ((condRK T x y).toNat : ℝ) := rfl
    have hTYB : ((rk (B ^ c) y).toNat : ℝ) = ((rk T y).toNat : ℝ) := rfl
    have hz_eq : ((rk t (encPair encBits encBits (x, y))).toNat : ℝ) =
        ((rk t z).toNat : ℝ) := rfl
    dsimp only [L_val] at hlog_Ta hterm_unp hterm_pad hc_sum_le ⊢
    linarith only [hunp_r, hunpY_r, hpadPair_r, hgood.2.2.2, hlog_Ta, hterm_unp, hterm_pad,
      hc_sum_le, hTB, hTYB, hz_eq]
  · set z := encPair encBits encBits (x, y)
    have hcond_xy : condRK T x y ≤ (x.length + cLen : ℕ) :=
      (condRKAt_mono_lam (by norm_num) _ _ _).trans (hLen_spec x y T hLen_small_le_T)
    have hrk_y : rk T y ≤ (y.length + cLen : ℕ) := by
      have h1 : pLen.eval (y.length + ([] : List Bool).length) ≤ T :=
        (hpLen_mono (by simp)).trans hLen_small_le_T
      exact (condRKAt_mono_lam (by norm_num) _ _ _).trans (hLen_spec y [] T h1)
    have hcond_ne : condRK T x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcond_xy
    have hrk_y_ne : rk T y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrk_y
    have hcond_nat : (condRK T x y).toNat ≤ n + cLen := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hcond_ne]
      exact_mod_cast (hx ▸ hcond_xy)
    have hrk_y_nat : (rk T y).toNat ≤ n + cLen := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrk_y_ne]
      exact_mod_cast (hy ▸ hrk_y)
    have hsmall_n : n ≤ α + tCut := by
      rcases not_and_or.mp hcond with h1 | h2
      · exact (not_lt.mp h1).trans (Nat.le_add_right _ _)
      · exact (hnt.trans (not_lt.mp h2)).trans (Nat.le_add_left _ _)
    have hsum_nat : (condRK T x y).toNat + (rk T y).toNat ≤ c * (α + 2) := by
      have h1 : (condRK T x y).toNat + (rk T y).toNat ≤ 2 * (α + tCut + cLen) := by omega
      have h2 : c_small ≤ c := (Nat.le_add_left c_small _).trans
        ((Nat.le_add_right _ 1).trans hc_out_le)
      have h3 : 2 * (α + tCut + cLen) ≤ c_small * (α + 2) := by
        dsimp only [c_small]
        nlinarith
      exact h1.trans (h3.trans (Nat.mul_le_mul_right _ h2))
    have hsum_r : ((condRK T x y).toNat : ℝ) + ((rk T y).toNat : ℝ) ≤
        (c : ℝ) * ((α : ℝ) + 2) := by exact_mod_cast hsum_nat
    have hlog1 : 1 ≤ Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
      have ht2 : (2 : ℝ) ≤ ((t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ t + 2)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) ht2
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hmul_le : (c : ℝ) * ((α : ℝ) + 2) ≤
      (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog1]) hc_nn
    have hrk_nn : (0 : ℝ) ≤ ((rk t z).toNat : ℝ) := by positivity
    have hTB : ((condRK (B ^ c) x y).toNat : ℝ) = ((condRK T x y).toNat : ℝ) := rfl
    have hTYB : ((rk (B ^ c) y).toNat : ℝ) = ((rk T y).toNat : ℝ) := rfl
    have hz_eq : ((rk t (encPair encBits encBits (x, y))).toNat : ℝ) =
        ((rk t z).toNat : ℝ) := rfl
    refine ⟨hcond_ne, hrk_y_ne, ?_⟩
    linarith only [hsum_r, hmul_le, hrk_nn, hTB, hTYB, hz_eq]

/-- **Lemma (`l:soi-worst-to-avg`, `sec_SoI.tex:332`)**:
Almost-everywhere worst-case symmetry of information for `rK^t` with computational depth implies
almost-everywhere average-case symmetry of information for `rK^t`. -/
theorem lemma_soiWorstToAvg (hWorst : AEWorstSoICD) : AEAvgSoI := by
  have hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F := lemma_worstSoICDToNoOWF_ae hWorst
  intro D hD
  refine lemma_avgCodingToSoI_ae (fun {E} hE => ?_) hD
  obtain ⟨c, d, _, _, _, hp_ge, hspec⟩ := thm_optimalCodingAE hnoIO hE
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 2) ^ d
  refine ⟨p, fun m => ?_, fun n k => ?_⟩
  · have hp2 := hp_ge 0 m
    simpa [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] using hp2
  · have hs := (hspec n k).1
    simpa [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] using hs

/-- **Theorem (`t:OWF-ae`, `main.tex:229`)**:
Characterizations of infinitely-often one-way functions via almost-everywhere average-case and
computational-depth worst-case coding and symmetry of information for `rK^t`. -/
theorem thm_OWF_ae :
    List.TFAE
      [¬ ∃ F : List Bool → List Bool, IOOneWay F,
       AEAvgCoding,
       AEWorstCodingCD,
       AEAvgSoI,
       AEWorstSoICD] := by
  tfae_have 1 → 2 := fun hnoIO _ hD => by
    obtain ⟨c, d, _, _, _, hp_ge, hspec⟩ := thm_optimalCodingAE hnoIO hD
    let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + Polynomial.C 2) ^ d
    refine ⟨p, fun m => ?_, fun n k => ?_⟩
    · have hp2 := hp_ge 0 m
      simpa [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] using hp2
    · have hs := (hspec n k).1
      simpa [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] using hs
  tfae_have 2 → 3 := lemma_codingAvgToWorst
  tfae_have 3 → 2 := lemma_codingWorstToAvg
  tfae_have 2 → 4 := lemma_avgCodingToSoI_ae
  tfae_have 4 → 5 := lemma_soiAvgToWorst
  tfae_have 5 → 4 := lemma_soiWorstToAvg
  tfae_have 5 → 1 := lemma_worstSoICDToNoOWF_ae
  tfae_finish

end Papers.arxiv_2409_12744
