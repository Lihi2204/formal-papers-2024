module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
import Papers.arxiv_2404_13699.SVSIConstruction
import Papers.arxiv_2404_13699.SlotDistinguisher
import Papers.arxiv_2404_13699.QuantumGadgets
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# EFI Pairs Imply IV-OWSGs via SV-SI-OWSGs

This module completes Section 4 of Malavolta, Morimae, Walter, and Yamakawa,
*"Exponential Quantum One-Wayness and EFI Pairs"* (`arXiv:2404.13699`):

* Lemma 3 (`lem:efi-to-sv-si-owsg`, `main.tex:1290`, citing Morimae–Yamakawa 2022, Theorem 7.8):
  the existence of EFI pairs implies the existence of secretly-verifiable, statistically-invertible
  one-way state generators (SV-SI-OWSGs).
* Theorem 2 (`thm1`, `main.tex:1296`): the existence of EFI pairs implies the existence of
  inefficiently-verifiable one-way state generators (IV-OWSGs).

## Main results

* `Papers.arxiv_2404_13699.exists_svsiOWSG_of_efiPair`
* `Papers.arxiv_2404_13699.exists_ivOWSG_of_efiPair`
-/

public section

namespace Papers.arxiv_2404_13699

open Matrix Cslib Cslib.Crypto Cslib.Quantum Finset Filter Turing.MultiTapeTM
open scoped BigOperators NNReal ComplexOrder

/-! ### Computational Non-Invertibility via Non-Uniform Hybrid Reduction -/

section HybridReduction

/-- Computational non-invertibility of `svsiCore E m hm` via a hybrid argument over all
`L n = t n * (n * m n)` EFI state slots. -/
private lemma svsiCore_compNonInvertible (E : EFIPair) (m : ℕ → ℕ)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    ∀ (t : ℕ → ℕ), PolynomiallyBounded t →
      ∀ A : NonUniformQPTKeyAdversary (fun n => t n * (svsiCore E m hm).stateWires n) id,
        ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
          ∀ᶠ n in atTop,
            ∑ k : Fin n → Bool, (svsiCore E m hm).keyProb n k *
              A.outputProb n ((svsiCore E m hm).tensorState t n k) k ≤ (ε n : ℝ) := by
  intro t ht A
  let L : ℕ → ℕ := fun n => t n * (n * m n)
  let hyb (n : ℕ) (k : Fin n → Bool) (l : ℕ) : Fin (L n) → Bool := fun u =>
    if u.1 < l then k (slotKeyIdx (t n) n (m n) u) else false
  let adv (n : ℕ) (l : Fin (L n)) (k : Fin n → Bool) : ℝ :=
    |A.outputProb n (flatProdState E t m n (Function.update (hyb n k l.1) l false)) k -
      A.outputProb n (flatProdState E t m n (Function.update (hyb n k l.1) l true)) k|
  have hmax (n : ℕ) (hL : 0 < L n) :
      ∃ p : Fin (L n) × (Fin n → Bool),
        ∀ q : Fin (L n) × (Fin n → Bool), adv n q.1 q.2 ≤ adv n p.1 p.2 := by
    have hne : (Finset.univ : Finset (Fin (L n) × (Fin n → Bool))).Nonempty :=
      ⟨(⟨0, hL⟩, fun _ => false), Finset.mem_univ _⟩
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (fun q => adv n q.1 q.2) hne
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
  let l₀ (n : ℕ) (hL : 0 < L n) : Fin (L n) := (Classical.choose (hmax n hL)).1
  let k₀ (n : ℕ) : Fin n → Bool :=
    if hL : 0 < L n then (Classical.choose (hmax n hL)).2 else fun _ => false
  let β (n : ℕ) : Fin (L n) → Bool :=
    if hL : 0 < L n then hyb n (k₀ n) (l₀ n hL).1 else fun _ => false
  obtain ⟨D, hD⟩ := exists_distinguisher_for_slot E t m ht hm.polynomiallyBounded A l₀ β k₀
  obtain ⟨εD, hεD_neg, hεD_ev⟩ := E.compIndistinguishable D
  let ε : ℕ → ℝ≥0 := fun n => (1 / 2 : ℝ≥0) ^ n + (L n : ℝ≥0) * εD n
  have hε_neg : Negligible ε := by
    have h1 : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
    have hL_poly : PolynomiallyBounded L :=
      ht.mul (PolynomiallyBounded.id.mul hm.polynomiallyBounded)
    exact h1.add_fun (hεD_neg.polynomiallyBounded_mul hL_poly)
  refine ⟨ε, hε_neg, ?_⟩
  filter_upwards [hεD_ev] with n hn
  rw [← E.state_eq_reindex false n, ← E.state_eq_reindex true n] at hn
  simp_rw [svsiCore_keyProb, tensorState_svsiCore_eq_flatProdState]
  have hbase : ∑ k : Fin n → Bool, (1 / 2 : ℝ) ^ n *
      A.outputProb n (flatProdState E t m n (fun _ => false)) k = (1 / 2 : ℝ) ^ n := by
    rw [← Finset.mul_sum]
    have hsum := A.sum_outputProb n (isDensityMatrix_flatProdState E t m n (fun _ => false))
    exact (congrArg ((1 / 2 : ℝ) ^ n * ·) hsum).trans (mul_one _)
  by_cases hL : 0 < L n
  · have htele (k : Fin n → Bool) :
        A.outputProb n (flatProdState E t m n (fun u => k (slotKeyIdx (t n) n (m n) u))) k -
          A.outputProb n (flatProdState E t m n (fun _ => false)) k ≤
        ∑ l : Fin (L n), adv n l k := by
      have h0 : hyb n k 0 = fun _ => false := by funext u; simp [hyb]
      have hL_eq : hyb n k (L n) = fun u => k (slotKeyIdx (t n) n (m n) u) := by
        funext u; simp [hyb, u.2]
      rw [← h0, ← hL_eq]
      have hsum : ∀ p (hp : p ≤ L n),
          A.outputProb n (flatProdState E t m n (hyb n k p)) k -
            A.outputProb n (flatProdState E t m n (hyb n k 0)) k ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin (L n) => l.1 < p), adv n l k := by
        intro p hp
        induction p with
        | zero => simp
        | succ p ih =>
          have hp' : p ≤ L n := by omega
          let pFin : Fin (L n) := ⟨p, by omega⟩
          have hfilt : (Finset.univ.filter fun l : Fin (L n) => l.1 < p + 1) =
              insert pFin (Finset.univ.filter fun l : Fin (L n) => l.1 < p) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro h; by_cases he : l.1 = p
              · exact Or.inl (Fin.ext he)
              · exact Or.inr (by omega)
            · rintro (rfl | h) <;> [simp [pFin]; omega]
          rw [hfilt, Finset.sum_insert (by simp [pFin])]
          have hstep :
              A.outputProb n (flatProdState E t m n (hyb n k (p + 1))) k -
                A.outputProb n (flatProdState E t m n (hyb n k p)) k ≤ adv n pFin k := by
            have hleft : Function.update (hyb n k p) pFin false = hyb n k p := by
              funext u
              by_cases hu : u = pFin
              · subst hu; simp [hyb, pFin]
              · simp [Function.update_of_ne hu]
            have hright : Function.update (hyb n k p) pFin (k (slotKeyIdx (t n) n (m n) pFin)) =
                hyb n k (p + 1) := by
              funext u
              by_cases hu : u = pFin
              · subst hu; simp [hyb, pFin]
              · have hne : u.1 ≠ p := fun h => hu (Fin.ext h)
                rw [Function.update_of_ne hu]; dsimp only [hyb]
                have hiff : u.1 < p ↔ u.1 < p + 1 := by omega
                by_cases h : u.1 < p
                · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
                · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
            cases hb : k (slotKeyIdx (t n) n (m n) pFin)
            · rw [hb] at hright; rw [← hright, hleft, sub_self]; exact abs_nonneg _
            · rw [hb] at hright
              rw [← hleft, ← hright]
              dsimp only [adv]
              rw [abs_sub_comm]
              exact le_abs_self _
          linarith [ih hp']
      have hfull := hsum (L n) le_rfl
      have hall : (Finset.univ.filter fun l : Fin (L n) => l.1 < L n) = Finset.univ := by
        ext l; simp
      rwa [hall] at hfull
    have hmax_spec := Classical.choose_spec (hmax n hL)
    have hk0_eq : k₀ n = (Classical.choose (hmax n hL)).2 := dite_eq_left hL
    have hβ_eq : β n = hyb n (k₀ n) (l₀ n hL).1 := dite_eq_left hL
    have hadv_D : adv n (l₀ n hL) (k₀ n) ≤ (εD n : ℝ) := by
      have hD0 := hD n hL false
      have hD1 := hD n hL true
      rw [hβ_eq] at hD0 hD1
      dsimp only [adv]
      rw [← hD0, ← hD1]
      exact hn
    have hdiff :
        (∑ k : Fin n → Bool, (1 / 2 : ℝ) ^ n *
            A.outputProb n (flatProdState E t m n (fun u => k (slotKeyIdx (t n) n (m n) u))) k) -
          (1 / 2 : ℝ) ^ n ≤ (L n : ℝ) * (εD n : ℝ) := by
      conv_lhs => arg 2; rw [← hbase]
      rw [← Finset.sum_sub_distrib]
      calc ∑ k : Fin n → Bool,
              ((1 / 2 : ℝ) ^ n *
                A.outputProb n (flatProdState E t m n (fun u => k (slotKeyIdx (t n) n (m n) u))) k -
                (1 / 2 : ℝ) ^ n * A.outputProb n (flatProdState E t m n (fun _ => false)) k)
          = ∑ k : Fin n → Bool, (1 / 2 : ℝ) ^ n *
              (A.outputProb n (flatProdState E t m n (fun u => k (slotKeyIdx (t n) n (m n) u))) k -
                A.outputProb n (flatProdState E t m n (fun _ => false)) k) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ k : Fin n → Bool, (1 / 2 : ℝ) ^ n * ∑ l : Fin (L n), adv n l k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (htele k) (by positivity)
        _ ≤ ∑ k : Fin n → Bool, (1 / 2 : ℝ) ^ n * ∑ _l : Fin (L n), (εD n : ℝ) := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.sum_le_sum fun l _ => ?_
            have hle := hmax_spec (l, k)
            rw [← hk0_eq] at hle
            exact hle.trans hadv_D
        _ = (L n : ℝ) * (εD n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Fintype.card_fun, Fintype.card_bool]
            have hpow : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
              rw [← mul_pow]; norm_num
            calc ((2 ^ n : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ n * ((L n : ℝ) * (εD n : ℝ)))
                = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * ((L n : ℝ) * (εD n : ℝ)) := by push_cast; ring
              _ = (L n : ℝ) * (εD n : ℝ) := by rw [hpow, one_mul]
    have hε_cast : (ε n : ℝ) = (1 / 2 : ℝ) ^ n + (L n : ℝ) * (εD n : ℝ) := by
      dsimp only [ε]; push_cast; ring
    linarith
  · have hL0 : L n = 0 := by omega
    have hfun (k : Fin n → Bool) :
        (fun u : Fin (L n) => k (slotKeyIdx (t n) n (m n) u)) = (fun _ => false) := by
      funext u; exact False.elim (by rw [hL0] at u; exact Fin.elim0 u)
    dsimp only [L] at hfun
    simp_rw [hfun]
    rw [hbase]
    have hε_cast : (ε n : ℝ) = (1 / 2 : ℝ) ^ n + (L n : ℝ) * (εD n : ℝ) := by
      dsimp only [ε]; push_cast; ring
    rw [hε_cast]; linarith [show (0 : ℝ) ≤ (L n : ℝ) * (εD n : ℝ) by positivity]

end HybridReduction

/-! ### Lemma 3 (`lem:efi-to-sv-si-owsg`) and Theorem 2 (`thm1`) -/

/-- Lemma 3 (`lem:efi-to-sv-si-owsg`, `main.tex:1290`, citing Morimae–Yamakawa 2022, Theorem 7.8):
if EFI pairs exist, then SV-SI-OWSGs exist. -/
theorem exists_svsiOWSG_of_efiPair : Nonempty EFIPair → Nonempty SVSIOWSG := by
  rintro ⟨E⟩
  obtain ⟨m, hm, P, ε, hε_neg, hstat⟩ := svsiCore_statInvertible E
  exact ⟨{
    toStateGeneratorCore := svsiCore E m hm
    statInvertible := ⟨P, ε, hε_neg, hstat⟩
    compNonInvertible := svsiCore_compNonInvertible E m hm }⟩

/-- Theorem 2 (`thm1`, `main.tex:1296`): if EFI pairs exist, then IV-OWSGs exist. -/
theorem exists_ivOWSG_of_efiPair : Nonempty EFIPair → Nonempty IVOWSG := by
  intro hEFI
  obtain ⟨S⟩ := exists_svsiOWSG_of_efiPair hEFI
  obtain ⟨P, ε₁, hε₁_neg, hstat⟩ := S.statInvertible
  refine ⟨{
    toStateGeneratorCore := S.toStateGeneratorCore
    ver := fun n k' => (P n).map (fun a => decide (a = k'))
    correctness := by
      refine ⟨ε₁, hε₁_neg, ?_⟩
      filter_upwards [hstat] with n ⟨hgood, _⟩
      have hprob (k : Fin n → Bool) :
          ((P n).map (fun a => decide (a = k))).densityProb (S.state n k) true =
            (P n).densityProb (S.state n k) k := by
        simp only [POVM.densityProb, POVM.map_effect]
        have hfilt : (Finset.univ.filter fun a : Fin n → Bool => decide (a = k) = true) = {k} := by
          ext a; simp
        rw [hfilt, Finset.sum_singleton]
      simp_rw [hprob]
      calc 1 - (ε₁ n : ℝ)
          = (∑ k : Fin n → Bool, S.keyProb n k) * (1 - (ε₁ n : ℝ)) := by
            rw [S.sum_keyProb, one_mul]
        _ = ∑ k : Fin n → Bool, S.keyProb n k * (1 - (ε₁ n : ℝ)) := Finset.sum_mul ..
        _ ≤ ∑ k : Fin n → Bool, S.keyProb n k * (P n).densityProb (S.state n k) k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hgood k) (S.keyProb_nonneg n k)
    security := by
      intro t ht A
      obtain ⟨ε₂, hε₂_neg, hnoninv⟩ := S.compNonInvertible t ht A
      refine ⟨fun n => ε₂ n + ε₁ n, hε₂_neg.add_fun hε₁_neg, ?_⟩
      filter_upwards [hstat, hnoninv] with n ⟨_, hbad⟩ hni
      have hprob (k k' : Fin n → Bool) :
          ((P n).map (fun a => decide (a = k'))).densityProb (S.state n k) true =
            (P n).densityProb (S.state n k) k' := by
        simp only [POVM.densityProb, POVM.map_effect]
        have hfilt :
            (Finset.univ.filter fun a : Fin n → Bool => decide (a = k') = true) = {k'} := by
          ext a; simp
        rw [hfilt, Finset.sum_singleton]
      simp_rw [hprob]
      have hsplit (k : Fin n → Bool) :
          (∑ k' : Fin n → Bool,
            A.outputProb n (S.tensorState t n k) k' * (P n).densityProb (S.state n k) k') ≤
          A.outputProb n (S.tensorState t n k) k + (ε₁ n : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h1 : A.outputProb n (S.tensorState t n k) k * (P n).densityProb (S.state n k) k ≤
            A.outputProb n (S.tensorState t n k) k := by
          have hle1 : (P n).densityProb (S.state n k) k ≤ 1 := by
            have hs : ∑ a : Fin n → Bool, (P n).densityProb (S.state n k) a = 1 := by
              rw [(P n).sum_densityProb, (S.isDensityMatrix_state n k).trace_eq_one, Complex.one_re]
            have hle := Finset.single_le_sum
              (f := fun a => (P n).densityProb (S.state n k) a)
              (fun a _ => (P n).densityProb_nonneg (S.isDensityMatrix_state n k).posSemidef a)
              (Finset.mem_univ k)
            linarith
          have hnn := A.outputProb_nonneg n (S.isDensityMatrix_tensorState t n k).posSemidef k
          nlinarith
        have h2 : (∑ k' ∈ Finset.univ.erase k,
            A.outputProb n (S.tensorState t n k) k' * (P n).densityProb (S.state n k) k') ≤
            (ε₁ n : ℝ) := by
          calc ∑ k' ∈ Finset.univ.erase k,
                  A.outputProb n (S.tensorState t n k) k' * (P n).densityProb (S.state n k) k'
              ≤ ∑ k' ∈ Finset.univ.erase k,
                  A.outputProb n (S.tensorState t n k) k' * (ε₁ n : ℝ) :=
                Finset.sum_le_sum fun k' hk' =>
                  mul_le_mul_of_nonneg_left (hbad k k' (Finset.mem_erase.mp hk').1.symm)
                    (A.outputProb_nonneg n (S.isDensityMatrix_tensorState t n k).posSemidef k')
            _ = (∑ k' ∈ Finset.univ.erase k,
                  A.outputProb n (S.tensorState t n k) k') * (ε₁ n : ℝ) :=
                (Finset.sum_mul ..).symm
            _ ≤ 1 * (ε₁ n : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (NNReal.coe_nonneg _)
                have hs := A.sum_outputProb n (S.isDensityMatrix_tensorState t n k)
                have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.erase k)
                  (f := fun k' => A.outputProb n (S.tensorState t n k) k')
                  (fun k' =>
                    A.outputProb_nonneg n (S.isDensityMatrix_tensorState t n k).posSemidef k')
                exact hle.trans_eq hs
            _ = (ε₁ n : ℝ) := one_mul _
        linarith
      calc ∑ k : Fin n → Bool, S.keyProb n k *
              ∑ k' : Fin n → Bool,
                A.outputProb n (S.tensorState t n k) k' * (P n).densityProb (S.state n k) k'
          ≤ ∑ k : Fin n → Bool, S.keyProb n k *
              (A.outputProb n (S.tensorState t n k) k + (ε₁ n : ℝ)) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsplit k) (S.keyProb_nonneg n k)
        _ = (∑ k : Fin n → Bool, S.keyProb n k * A.outputProb n (S.tensorState t n k) k) +
              (∑ k : Fin n → Bool, S.keyProb n k) * (ε₁ n : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ (ε₂ n : ℝ) + 1 * (ε₁ n : ℝ) := by rw [S.sum_keyProb]; linarith
        _ = ((ε₂ n + ε₁ n : ℝ≥0) : ℝ) := by push_cast; ring }⟩

end Papers.arxiv_2404_13699
