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

public import Papers.arxiv_2409_12744.SymmetryOfInfoIOBase
import CslibFrontier.Computability.Kolmogorov.Uncomputability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Section 4 (Part 1b): SoI → No OWF and Theorem `t:OWF-io`

* `lemma_avgSoIToNoOWF_io` (`l:avg-soi-owf-io`, `sec_SoI.tex:106`):
  `IOAvgSoI → ¬ ∃ f, OneWay f` via `c:LW` (`exists_condKPlain_le_log_preimage`), padded pair
  distribution `D_f` (`padBits`), and the random-program-sampling inverter `A`.
* `thm_OWF_io` (`t:OWF-io`, `main.tex:177`): full 4-way equivalence.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Lemma `l:avg-soi-owf-io` (`sec_SoI.tex:106`): SoI → No OWF -/

private lemma clog_add_two_le (n : ℕ) : Nat.clog 2 (n + 2) + 1 ≤ n + 2 := by
  have h1 : n + 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ']; omega
  have h2 := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h1
  omega

private lemma two_pow_clog_add_two_le (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (Nat.clog 2 (n + 2) + 1) ≤ 12 * n := by
  have hcl1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h0
    have hcz : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
    rw [hcz, pow_zero] at hle
    omega
  have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := Nat.lt_of_not_le fun h => by
    have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
    omega
  have h4 : 2 ^ (Nat.clog 2 (n + 2) + 1) = 4 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
    rw [show Nat.clog 2 (n + 2) + 1 = (Nat.clog 2 (n + 2) - 1) + 2 by omega, pow_add]
    ring
  omega

theorem eval_inverter_lower_bound
    (MmaxFn sMaxFn tPolyFn : ℕ → ℕ) (n M : ℕ) (y p_v x : List Bool) (hxlen : x.length = n) :
    let y' := padBits M (y ++ [true])
    let tRun := tPolyFn M
    ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) M *
      ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
      BitString.uniformList p_v.length p_v *
      ((BitString.uniformList tRun).map fun coins =>
        decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
    ProbComp.eval (do
      let M' ← ProbComp.sampleBoundedIndex (MmaxFn n + 1)
      let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
      let prog ← BitString.sampleList s
      let tRun' := tPolyFn M'
      let coins ← BitString.sampleList tRun'
      let y'' := padBits M' (y ++ [true])
      match condRandRunFor prog y'' coins tRun' with
      | none => pure []
      | some x' => pure (x'.take n)) x := by
  intro y' tRun
  let tailCoins : List Bool → PMF (List Bool) := fun coins =>
    match condRandRunFor p_v y' coins tRun with
    | none => PMF.pure []
    | some z => PMF.pure (z.take n)
  have hstep1 :
      ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) M *
        ProbComp.eval (do
          let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
          let prog ← BitString.sampleList s
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x ≤
      ProbComp.eval (do
        let M' ← ProbComp.sampleBoundedIndex (MmaxFn n + 1)
        let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
        let prog ← BitString.sampleList s
        let tRun' := tPolyFn M'
        let coins ← BitString.sampleList tRun'
        let y'' := padBits M' (y ++ [true])
        match condRandRunFor prog y'' coins tRun' with
        | none => pure []
        | some x' => pure (x'.take n)) x := by
    let G1 : ℕ → PMF (List Bool) := fun m => ProbComp.eval do
      let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
      let prog ← BitString.sampleList s
      let coins ← BitString.sampleList (tPolyFn m)
      match condRandRunFor prog (padBits m (y ++ [true])) coins (tPolyFn m) with
      | none => pure []
      | some x' => pure (x'.take n)
    have h1_eq :
        ProbComp.eval (do
          let M' ← ProbComp.sampleBoundedIndex (MmaxFn n + 1)
          let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
          let prog ← BitString.sampleList s
          let tRun' := tPolyFn M'
          let coins ← BitString.sampleList tRun'
          let y'' := padBits M' (y ++ [true])
          match condRandRunFor prog y'' coins tRun' with
          | none => pure []
          | some x' => pure (x'.take n)) x =
        ∑' m, ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) m * (G1 m x) := by
      dsimp only [G1]
      rw [ProbComp.eval_bind, PMF.bind_apply]
    change ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) M * (G1 M x) ≤ _
    rw [h1_eq]
    exact le_tsum (fun m =>
      ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) m * (G1 m x)) M
  have hstep2 :
      ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
        ProbComp.eval (do
          let prog ← BitString.sampleList p_v.length
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x ≤
      ProbComp.eval (do
        let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
        let prog ← BitString.sampleList s
        let coins ← BitString.sampleList tRun
        match condRandRunFor prog y' coins tRun with
        | none => pure []
        | some x' => pure (x'.take n)) x := by
    let G2 : ℕ → PMF (List Bool) := fun s => ProbComp.eval do
      let prog ← BitString.sampleList s
      let coins ← BitString.sampleList tRun
      match condRandRunFor prog y' coins tRun with
      | none => pure []
      | some x' => pure (x'.take n)
    have h2_eq :
        ProbComp.eval (do
          let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
          let prog ← BitString.sampleList s
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x =
        ∑' s, ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) s * (G2 s x) := by
      dsimp only [G2]
      rw [ProbComp.eval_bind, PMF.bind_apply]
    change ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
      (G2 p_v.length x) ≤ _
    rw [h2_eq]
    exact le_tsum (fun s =>
      ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) s * (G2 s x)) p_v.length
  have hstep3 :
      BitString.uniformList p_v.length p_v *
        ((BitString.uniformList tRun).bind tailCoins) x ≤
      ProbComp.eval (do
        let prog ← BitString.sampleList p_v.length
        let coins ← BitString.sampleList tRun
        match condRandRunFor prog y' coins tRun with
        | none => pure []
        | some x' => pure (x'.take n)) x := by
    let G3 : List Bool → PMF (List Bool) := fun prog => ProbComp.eval do
      let coins ← BitString.sampleList tRun
      match condRandRunFor prog y' coins tRun with
      | none => pure []
      | some x' => pure (x'.take n)
    have h3_eq :
        ProbComp.eval (do
          let prog ← BitString.sampleList p_v.length
          let coins ← BitString.sampleList tRun
          match condRandRunFor prog y' coins tRun with
          | none => pure []
          | some x' => pure (x'.take n)) x =
        ∑' prog, BitString.uniformList p_v.length prog * (G3 prog x) := by
      dsimp only [G3]
      rw [ProbComp.eval_bind, BitString.eval_sampleList, PMF.bind_apply]
    rw [h3_eq]
    refine le_trans ?_ (le_tsum (fun prog =>
      BitString.uniformList p_v.length prog * (G3 prog x)) p_v)
    refine mul_le_mul' le_rfl (le_of_eq ?_)
    dsimp only [G3, tailCoins]
    rw [ProbComp.eval_bind, BitString.eval_sampleList]
    congr 2; funext coins
    cases condRandRunFor p_v y' coins tRun <;> simp
  have hstep4 :
      ((BitString.uniformList tRun).map fun coins =>
        decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
        ((BitString.uniformList tRun).bind tailCoins) x := by
    rw [PMF.map_apply, PMF.bind_apply]
    refine tsum_le_tsum (fun coins => ?_)
    by_cases hc : condRandRunFor p_v y' coins tRun = some (padBits M x)
    · simp only [hc, tailCoins, decide_true, ↓reduceIte, mul_one, PMF.pure_apply,
        ← hxlen, take_padBits, le_rfl]
    · simp [hc]
  refine le_trans ?_ hstep1
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul' le_rfl (le_trans ?_ hstep2)
  refine mul_le_mul' le_rfl (le_trans ?_ hstep3)
  exact mul_le_mul' le_rfl hstep4

theorem succProbability_ge_of_goodSet (f : List Bool → List Bool) (A : Inverter) (n : ℕ)
    (goodSet : Finset (BitString n)) (denom : ℝ) (hdenom : 0 < denom)
    (hGoodCard : 2 ^ n ≤ 2 * goodSet.card)
    (hpoint : ∀ y : List Bool, ∀ v ∈ goodSet.filter (fun z => f (List.ofFn z) = y),
      1 / ((denom / 2) *
        ((Finset.univ.filter fun z : BitString n => f (List.ofFn z) = y).card : ℝ)) ≤
        (ProbComp.eval (A n y) (List.ofFn v)).toReal) :
    1 / denom ≤ (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ) := by
  classical
  let imgF : BitString n → List Bool := fun z => f (List.ofFn z)
  let Y_img : Finset (List Bool) := Finset.univ.image imgF
  let F_y : List Bool → Finset (BitString n) := fun y =>
    Finset.univ.filter fun z : BitString n => imgF z = y
  let S_y : List Bool → Finset (BitString n) := fun y =>
    goodSet.filter fun z : BitString n => imgF z = y
  rw [Game.coe_succProbability]
  unfold inversionGame
  rw [ProbComp.eval_inversionExperiment, inversionExperiment_eq_bind_map,
    BitString.eval_sampleList,
    BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))]
  have hsum_eq :
      ∑ u : BitString n, (((2 : ℝ≥0∞) ^ n)⁻¹ *
        ((ProbComp.eval (A n (imgF u))).map fun x' =>
          decide (f x' = imgF u)) true).toReal =
      (1 / (2 : ℝ) ^ n) * ∑ u : BitString n,
        (((ProbComp.eval (A n (imgF u))).map fun x' =>
          decide (f x' = imgF u)) true).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      one_div]
  have hgoal_eq :
      ∑ a : BitString n, (((2 : ℝ≥0∞) ^ n)⁻¹ *
        (((fun x => (ProbComp.eval (A n (f x))).map fun x' =>
          f x' == f x) ∘ List.ofFn) a) true).toReal =
      ∑ u : BitString n, (((2 : ℝ≥0∞) ^ n)⁻¹ *
        ((ProbComp.eval (A n (imgF u))).map fun x' =>
          decide (f x' = imgF u)) true).toReal := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Function.comp_def, imgF]
    rw [show (fun x' => f x' == f (List.ofFn u)) =
        (fun x' => decide (f x' = f (List.ofFn u))) from
      funext fun x' => by by_cases h : f x' = f (List.ofFn u) <;> simp [h]]
  rw [hgoal_eq, hsum_eq]
  have hfib :
      (∑ y ∈ Y_img, ((S_y y).card : ℝ) / (denom / 2)) ≤
      ∑ u : BitString n,
        (((ProbComp.eval (A n (imgF u))).map fun x' =>
          decide (f x' = imgF u)) true).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := imgF)
      (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
    refine Finset.sum_le_sum fun y hy => ?_
    have hterm_lb : ∀ u ∈ F_y y,
        ((S_y y).card : ℝ) / ((denom / 2) * ((F_y y).card : ℝ)) ≤
        (((ProbComp.eval (A n (imgF u))).map fun x' =>
          decide (f x' = imgF u)) true).toReal := by
      intro u hu
      have huy : imgF u = y := (Finset.mem_filter.mp hu).2
      rw [huy, PMF.map_apply, ENNReal.tsum_toReal_eq (fun x' => by
        by_cases h : f x' = y <;> simp [h, PMF.apply_ne_top])]
      have hsum_sub :
          ∑ v ∈ S_y y, (ProbComp.eval (A n y) (List.ofFn v)).toReal ≤
          ∑' x' : List Bool, (if true = decide (f x' = y) then
            ProbComp.eval (A n y) x' else 0).toReal := by
        have hfin_eq :
            ∑ v ∈ S_y y, (ProbComp.eval (A n y) (List.ofFn v)).toReal =
            ∑ x' ∈ (S_y y).image List.ofFn, (if true = decide (f x' = y) then
              ProbComp.eval (A n y) x' else 0).toReal := by
          rw [Finset.sum_image (fun a _ b _ h => List.ofFn_injective h)]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hfv : f (List.ofFn v) = y := (Finset.mem_filter.mp hv).2
          simp [hfv]
        rw [hfin_eq]
        refine Summable.sum_le_tsum _ (fun x' _ => ENNReal.toReal_nonneg) ?_
        refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun x' => by
          split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
          (Cslib.Probability.PMF.summable_toReal _)
      refine le_trans ?_ (hsum_sub.trans_eq (tsum_congr fun _ => by split_ifs <;> rfl))
      calc ((S_y y).card : ℝ) / ((denom / 2) * ((F_y y).card : ℝ))
          = ∑ _v ∈ S_y y, (1 : ℝ) / ((denom / 2) * ((F_y y).card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ∑ v ∈ S_y y, (ProbComp.eval (A n y) (List.ofFn v)).toReal :=
            Finset.sum_le_sum fun v hv => hpoint y v hv
    have hFy_ne : ((F_y y).card : ℝ) ≠ 0 := by
      rcases Finset.mem_image.mp hy with ⟨z, _, hz⟩
      have hpos : 0 < (F_y y).card := Finset.card_pos.mpr ⟨z, by simp [F_y, hz]⟩
      exact_mod_cast hpos.ne'
    calc ((S_y y).card : ℝ) / (denom / 2)
        = ((F_y y).card : ℝ) * (((S_y y).card : ℝ) / ((denom / 2) * ((F_y y).card : ℝ))) := by
          field_simp [hFy_ne]
      _ = ∑ _u ∈ F_y y, ((S_y y).card : ℝ) / ((denom / 2) * ((F_y y).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ F_y y, (((ProbComp.eval (A n (imgF u))).map fun x' =>
            decide (f x' = imgF u)) true).toReal :=
          Finset.sum_le_sum hterm_lb
  have hsum_Sy :
      ∑ y ∈ Y_img, ((S_y y).card : ℝ) / (denom / 2) =
      (goodSet.card : ℝ) / (denom / 2) := by
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter, S_y, Y_img, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, -, hz, -⟩; exact hz
      · intro hz; exact ⟨imgF z, ⟨z, rfl⟩, hz, rfl⟩
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      exact h1.symm.trans h2
  have hmul_good :
      (1 : ℝ) / denom ≤ (1 / (2 : ℝ) ^ n) * ((goodSet.card : ℝ) / (denom / 2)) := by
    have hcard_r : (2 : ℝ) ^ n ≤ 2 * (goodSet.card : ℝ) := by exact_mod_cast hGoodCard
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ hdenom (mul_pos hpow_pos (by linarith))]
    nlinarith
  exact hmul_good.trans (mul_le_mul_of_nonneg_left (hsum_Sy ▸ hfib) (by positivity))

/-- **Lemma (`l:avg-soi-owf-io`, `sec_SoI.tex:106`)**:
infinitely-often average-case symmetry of information for `rK^t` implies no one-way function
exists. -/
theorem lemma_avgSoIToNoOWF_io (hSoI : IOAvgSoI) : ¬ ∃ f : List Bool → List Bool, OneWay f := by
  rintro ⟨f, hf⟩
  have hpad_poly : ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encUnary encBits)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst encUnary encBits)
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))))
  obtain ⟨c_f, d_f, hf_len⟩ := hf.polyTime.polyBounded_length.exists_le
  have hf_len' : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length ≤ c_f * (n + 1) ^ d_f :=
    fun n x hx => by simpa [encBits_apply, hx] using hf_len x
  let P : Polynomial ℕ :=
    Polynomial.C (c_f + 1) * (Polynomial.X + Polynomial.C 2) ^ (d_f + 1) + Polynomial.C 1
  have hP_strict : StrictMono P.eval := fun a b hab => by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    have hpow : (a + 2) ^ (d_f + 1) < (b + 2) ^ (d_f + 1) :=
      Nat.pow_lt_pow_left (by omega) (Nat.succ_ne_zero d_f)
    nlinarith
  have hP_len : ∀ (n : ℕ) (x : List Bool), x.length = n → (f x).length + 1 ≤ P.eval n := by
    intro n x hx
    have h1 := hf_len' n x hx
    have hpow : (n + 1) ^ d_f ≤ (n + 2) ^ (d_f + 1) :=
      (Nat.pow_le_pow_left (by omega) d_f).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    have hmul : c_f * (n + 1) ^ d_f ≤ c_f * (n + 2) ^ (d_f + 1) := Nat.mul_le_mul_left c_f hpow
    have h1_pow : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hP_gt : ∀ n, n < P.eval n := fun n => by
    have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : n + 2 ≤ (n + 2) ^ (d_f + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  let C_P : ℕ := (c_f + 1) * 2 ^ (d_f + 1) + 1
  have hP_succ_le : ∀ n, P.eval (n + 1) ≤ C_P * (n + 2) ^ (d_f + 1) := fun n => by
    have hpow : (n + 1 + 2) ^ (d_f + 1) ≤ 2 ^ (d_f + 1) * (n + 2) ^ (d_f + 1) := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, C_P]
    nlinarith
  have hfindLe_poly := computableInPolyTime_findLe P
  let D_f : ℕ → PMF (List Bool × List Bool) := fun M =>
    if _ : P.eval 0 ≤ M then
      (BitString.sampleList (findLe P M)).eval.map fun x =>
        (padBits M x, padBits M (f x ++ [true]))
    else
      PMF.pure (List.replicate M false, List.replicate M false)
  have hD_f : PolySamplablePair D_f := by
    refine ⟨fun M xy hxy => ?_, ?_⟩
    · dsimp only [D_f] at hxy
      split_ifs at hxy with hM0
      · rw [PMF.mem_support_map_iff] at hxy
        rcases hxy with ⟨x, hx, rfl⟩
        rw [BitString.eval_sampleList] at hx
        have hxlen : x.length = findLe P M := BitString.length_of_mem_support_uniformList hx
        have hnM : findLe P M ≤ M := findLe_le_self P M
        have hfx : (f x ++ [true]).length ≤ M := by
          have := hP_len (findLe P M) x hxlen
          obtain ⟨hPm, _⟩ := findLe_spec hP_strict hM0
          simp only [List.length_append, List.length_singleton]
          omega
        exact ⟨length_padBits (hxlen ▸ hnM), length_padBits hfx⟩
      · rw [PMF.mem_support_pure_iff] at hxy
        subst hxy
        simp
    · let sample : ℕ → ProbComp (List Bool × List Bool) := fun M => do
        let x ← BitString.sampleList (findLe P M)
        if P.eval 0 ≤ M then
          pure (padBits M x, padBits M (f x ++ [true]))
        else
          pure (List.replicate M false, List.replicate M false)
      refine ⟨sample, ?_, fun M => ?_⟩
      · refine IsPPTOn.bind_with hfindLe_poly.sampleList ?_
        have heq_pure :
            (fun pair : ℕ × List Bool =>
              if P.eval 0 ≤ pair.1 then pure (padBits pair.1 pair.2,
                padBits pair.1 (f pair.2 ++ [true]))
              else pure (List.replicate pair.1 false, List.replicate pair.1 false)) =
            (fun pair : ℕ × List Bool =>
              (pure (if P.eval 0 ≤ pair.1 then
                (padBits pair.1 pair.2, padBits pair.1 (f pair.2 ++ [true]))
              else (List.replicate pair.1 false, List.replicate pair.1 false)) :
                ProbComp (List Bool × List Bool))) := by
          funext pair; split_ifs <;> rfl
        rw [heq_pure]
        refine ComputableInPolyTime.isPPTOn ?_
        let EIn := encPair encUnary encBits
        have hM : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) EIn encUnary :=
          ComputableInPolyTime.fst encUnary encBits
        have hx : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) EIn encBits :=
          ComputableInPolyTime.snd encUnary encBits
        have hcond : ComputableInPolyTime
            (fun p : ℕ × List Bool => decide (P.eval 0 ≤ p.1)) EIn encBool := by
          have h0 := ComputableInPolyTime.const (encIn := EIn) (encOut := encUnary) (P.eval 0)
          have hmin := ComputableInPolyTime.unary_min' h0 hM
          exact (ComputableInPolyTime.unary_beq hmin h0).of_enc_eq fun p =>
            congrArg encBool <| Bool.eq_iff_iff.mpr <| by
              by_cases h : P.eval 0 ≤ p.1 <;> simp [h, beq_iff_eq]
        have hT : ComputableInPolyTime
            (fun p : ℕ × List Bool => (padBits p.1 p.2, padBits p.1 (f p.2 ++ [true])))
            EIn (encPair encBits encBits) := by
          have hp1 := hpad_poly.comp (hM.prod hx)
          have hf1 := ComputableInPolyTime.bitsAppend (hf.polyTime.comp hx)
            (ComputableInPolyTime.const [true])
          have hp2 := hpad_poly.comp (hM.prod hf1)
          exact hp1.prod hp2
        have hF : ComputableInPolyTime
            (fun p : ℕ × List Bool => (List.replicate p.1 false, List.replicate p.1 false))
            EIn (encPair encBits encBits) := by
          have hr := (ComputableInPolyTime.bitsReplicate false).comp hM
          exact hr.prod hr
        exact (ComputableInPolyTime.ite' hcond hT hF).of_enc_eq fun p => by
          by_cases h : P.eval 0 ≤ p.1 <;> simp [h]
      · dsimp only [sample, D_f]
        rw [ProbComp.eval_bind, BitString.eval_sampleList]
        by_cases h : P.eval 0 ≤ M
        · simp only [h, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure]
          exact (PMF.bind_pure_comp _ _).symm
        · simp only [h, ↓reduceDIte, ↓reduceIte, ProbComp.eval_pure, PMF.bind_const]
  -- Apply `hSoI` to `D_f` with `q = 4`.
  obtain ⟨pSoI, hpSoI_ge, hfreq⟩ := hSoI hD_f (Polynomial.C 4) (fun n => by simp)
  have hf1_poly : ComputableInPolyTime (fun x : List Bool => f x ++ [true]) encBits encBits :=
    ComputableInPolyTime.bitsAppend hf.polyTime (ComputableInPolyTime.const [true])
  obtain ⟨pPair, cPair, hpPair_ge, hpPair_mono, hpair_fn⟩ := exists_rk_pair_fn_le_rk hf1_poly
  obtain ⟨pPadPair, cPadPair, hpPadPair_ge, hpPadPair_mono, hpadPair_bd⟩ := exists_rk_pair_padBits
  obtain ⟨pL, cL, hpL_ge, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
  obtain ⟨c_rk, hc_rk⟩ := exists_kPlain_le_rk_add
  have hcomp_unp : Computable (fun m : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) m)
        (Encodable.encode ([] : List Bool)) (fun w => Encodable.encode (unpadTrue w))) :=
    Computable.option_casesOn Primrec.decode.to_comp
      (Computable.const (Encodable.encode ([] : List Bool)))
      ((Primrec.encode.to_comp.comp (computable_unpadTrue.comp Computable.snd)).to₂)
  obtain ⟨c_unp, hc_unp⟩ := exists_complexity_universal_comp_le hcomp_unp
  obtain ⟨c_chain, hc_chain⟩ := exists_kPlain_le_condKPlain_add_kPlain
  obtain ⟨c_pre, hc_pre⟩ :=
    exists_condKPlain_le_log_preimage hf.polyTime.isComputable.computable_bits
  obtain ⟨b_unif, hb_unif⟩ := incompressible_kPlain_uniform
  -- Assemble the simulation time bound `tPoly` as a polynomial in `M`.
  let pT1 : Polynomial ℕ := pPair.comp (pL + Polynomial.X)
  let pT2 : Polynomial ℕ := pPadPair.comp (pT1 + Polynomial.X)
  let tPoly : Polynomial ℕ := pSoI + pL + pT2 + Polynomial.C 2
  have htPoly_ge : ∀ M, pSoI.eval M ≤ tPoly.eval M := fun M => by
    simp only [tPoly, Polynomial.eval_add]; omega
  obtain ⟨cTP, dTP, htPoly_bd⟩ := (ComputableInPolyTime.unary_eval tPoly).polyBounded.exists_le
  -- Bound `tPoly.eval M` for `M ≤ C_P * (n + 2)^(d_f + 1)`.
  have htPoly_n_bd : ∀ M n : ℕ, M ≤ C_P * (n + 2) ^ (d_f + 1) →
      tPoly.eval M ≤ cTP * ((C_P + 2) * (n + 2) ^ (d_f + 1)) ^ dTP := by
    intro M n hM
    have h1 : tPoly.eval M ≤ cTP * (M + 1) ^ dTP := by
      simpa [encUnary_apply] using htPoly_bd M
    have hpow1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : M + 1 ≤ (C_P + 2) * (n + 2) ^ (d_f + 1) := by nlinarith
    exact h1.trans (Nat.mul_le_mul_left cTP (Nat.pow_le_pow_left h2 dTP))
  let K_log : ℕ :=
    Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) + (dTP + 1) * (d_f + 1) + 1
  let C_extra : ℕ :=
    (cPadPair + cPair + c_chain + 1) * K_log + cL + c_rk + c_unp + c_pre + b_unif + 10
  let MmaxFn : ℕ → ℕ := fun n => P.eval (n + 1)
  let sMaxFn : ℕ → ℕ := fun n => (C_extra + 2) * (MmaxFn n + 2)
  let A : Inverter := fun n y => do
    let M ← ProbComp.sampleBoundedIndex (MmaxFn n + 1)
    let s ← ProbComp.sampleBoundedIndex (sMaxFn n + 1)
    let prog ← BitString.sampleList s
    let tRun := tPoly.eval M
    let coins ← BitString.sampleList tRun
    let y' := padBits M (y ++ [true])
    match condRandRunFor prog y' coins tRun with
    | none => pure []
    | some x' => pure (x'.take n)
  have hA_ppt : IsPPT encBits A := by
    let EIn := encPair encUnary encBits
    have hMmax : ComputableInPolyTime (fun p : ℕ × List Bool => MmaxFn p.1 + 1) EIn encUnary :=
      ComputableInPolyTime.unary_add' ((ComputableInPolyTime.unary_eval P).comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encBits)
          (ComputableInPolyTime.const 1))) (ComputableInPolyTime.const 1)
    have hsMax : ComputableInPolyTime (fun p : ℕ × List Bool => sMaxFn p.1 + 1) EIn encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (C_extra + 2)) (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.unary_eval P).comp (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.fst encUnary encBits) (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.const 2))) (ComputableInPolyTime.const 1)
    refine IsPPTOn.isPPT ?_
    refine IsPPTOn.bind_with (isPPTOn_sampleBoundedIndex hMmax) ?_
    refine IsPPTOn.bind_with
      (isPPTOn_sampleBoundedIndex (hsMax.comp (ComputableInPolyTime.fst EIn encUnary))) ?_
    have hs_in : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × ℕ => q.2)
        (encPair (encPair EIn encUnary) encUnary) encUnary := ComputableInPolyTime.snd _ encUnary
    refine IsPPTOn.bind_with hs_in.sampleList ?_
    have htRun : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool => tPoly.eval q.1.1.2)
        (encPair (encPair (encPair EIn encUnary) encUnary) encBits) encUnary :=
      (ComputableInPolyTime.unary_eval tPoly).comp ((ComputableInPolyTime.snd EIn encUnary).comp
        ((ComputableInPolyTime.fst _ encUnary).comp (ComputableInPolyTime.fst _ encBits)))
    refine IsPPTOn.bind_with htRun.sampleList ?_
    have heq_pure :
        (fun pair : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × List Bool =>
          let y' := padBits pair.1.1.1.2 (pair.1.1.1.1.2 ++ [true])
          match condRandRunFor pair.1.2 y' pair.2 (tPoly.eval pair.1.1.1.2) with
          | none => (pure [] : ProbComp (List Bool))
          | some x' => pure (x'.take pair.1.1.1.1.1)) =
        (fun pair : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) × List Bool =>
          let y' := padBits pair.1.1.1.2 (pair.1.1.1.1.2 ++ [true])
          pure (Option.elim (condRandRunFor pair.1.2 y' pair.2 (tPoly.eval pair.1.1.1.2))
            [] (fun x' => x'.take pair.1.1.1.1.1))) := by
      funext pair
      dsimp only
      cases hc : condRandRunFor pair.1.2 (padBits pair.1.1.1.2 (pair.1.1.1.1.2 ++ [true]))
        pair.2 (tPoly.eval pair.1.1.1.2) <;> simp
    rw [heq_pure]
    refine ComputableInPolyTime.isPPTOn ?_
    let EF := encPair (encPair (encPair (encPair EIn encUnary) encUnary) encBits) encBits
    have hEIn : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.1.1.1.1) EF EIn :=
      (ComputableInPolyTime.fst EIn encUnary).comp ((ComputableInPolyTime.fst _ encUnary).comp
        ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.fst _ encBits)))
    have hn : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.1.1.1.1.1) EF encUnary :=
          (ComputableInPolyTime.fst encUnary encBits).comp hEIn
    have hy : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.1.1.1.1.2) EF encBits :=
          (ComputableInPolyTime.snd encUnary encBits).comp hEIn
    have hM : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.1.1.1.2) EF encUnary :=
      (ComputableInPolyTime.snd EIn encUnary).comp ((ComputableInPolyTime.fst _ encUnary).comp
        ((ComputableInPolyTime.fst _ encBits).comp (ComputableInPolyTime.fst _ encBits)))
    have hprog : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.1.2) EF encBits :=
      (ComputableInPolyTime.snd _ encBits).comp (ComputableInPolyTime.fst _ encBits)
    have hcoins : ComputableInPolyTime (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × List Bool) ×
        List Bool => q.2) EF encBits := ComputableInPolyTime.snd _ encBits
    have ht := (ComputableInPolyTime.unary_eval tPoly).comp hM
    have hy' := hpad_poly.comp
      (hM.prod (ComputableInPolyTime.bitsAppend hy (ComputableInPolyTime.const [true])))
    have hrun := computableInPolyTime_condRandRunFor.comp
      (((hprog.prod hy').prod hcoins).prod ht)
    exact ComputableInPolyTime.optionElimWithInput hrun (ComputableInPolyTime.const [])
      (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ encBits)
        (hn.comp (ComputableInPolyTime.fst _ encBits)))
  have hneg := hf.inversion_negligible A hA_ppt
  let polyDeg : ℕ := 2 * (d_f + 1) + C_extra + 1
  let C_M : ℕ := 2 * (C_P * 3 ^ (d_f + 1) + 2)
  let C_s : ℕ := 2 * ((C_extra + 2) * (C_P * 3 ^ (d_f + 1) + 2) + 2)
  let C_tot : ℕ := 3 * C_M * C_s * 12 ^ C_extra
  have hneg_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ polyDeg *
        (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ)) < 1 := by
    have h1 := hneg polyDeg
    have hlt := h1.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < 1 by norm_num))
    filter_upwards [hlt] with n hn
    exact_mod_cast hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hneg_ev
  let N_thresh : ℕ := max (max N₀ 2) (C_tot + 1)
  obtain ⟨M, hSoI_M, hM_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (P.eval N_thresh))).exists
  have hM0 : P.eval 0 ≤ M := (hP_strict.monotone (Nat.zero_le _)).trans hM_ge
  set n := findLe P M
  obtain ⟨hPn_le, hM_lt⟩ := findLe_spec hP_strict hM0
  have hn_ge : N_thresh ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle : P.eval (findLe P M + 1) ≤ P.eval N_thresh :=
      hP_strict.monotone (Nat.succ_le_of_lt hlt)
    omega
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right N₀ 2) (le_max_left _ _)) hn_ge
  have hn1 : 1 ≤ n := by omega
  have hnN0 : N₀ ≤ n := le_trans (le_trans (le_max_left N₀ 2) (le_max_left _ _)) hn_ge
  have hnC : C_tot + 1 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_le_M : n ≤ M := findLe_le_self P M
  have hM_le_bd : M ≤ C_P * (n + 2) ^ (d_f + 1) := le_trans hM_lt.le (hP_succ_le n)
  have hM_le_max : M ≤ MmaxFn n := hM_lt.le
  let tRun := tPoly.eval M
  have htSoI := hSoI_M tRun (htPoly_ge M)
  have hDf_eq : D_f M =
      (BitString.sampleList n).eval.map fun x =>
        (padBits M x, padBits M (f x ++ [true])) := by
    dsimp only [D_f, n]
    simp only [hM0, ↓reduceDIte]
  have hSoI_unif : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide (condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
          rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
          rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
          ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
            ((rk tRun (encPair encBits encBits
              (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
              ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) +
              Real.logb 2 (tRun : ℝ))) true).toReal := by
    rw [hDf_eq, BitString.eval_sampleList, PMF.map_comp] at htSoI
    simpa [Function.comp_def] using htSoI
  let α_unif : ℝ := (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2
  have h2α : (2 : ℝ) ^ α_unif = 4 * ((n + 2 : ℕ) : ℝ) ^ b_unif := by
    rw [show α_unif = (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2 from rfl,
      Real.rpow_add (by norm_num), mul_comm (b_unif : ℝ) _, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast]
    norm_num; ring
  have hUnif_good : 1 - 1 / (4 : ℝ) ≤
      (((BitString.uniformList n).map fun x =>
        decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true).toReal := by
    have hinc := hb_unif n α_unif
    have hcomp := Probability.PMF.map_not_true (BitString.uniformList n) fun x =>
      decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)
    have hle : (((BitString.uniformList n).map fun x =>
        decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) true).toReal ≤ 1 / (4 : ℝ) := by
      refine hinc.trans (le_of_eq ?_)
      rw [h2α]
      have hn2 : ((n + 2 : ℕ) : ℝ) ^ b_unif ≠ 0 := by positivity
      field_simp [hn2]
    have hmap_eq :
        ((BitString.uniformList n).map fun x =>
          decide ((n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) =
        ((BitString.uniformList n).map fun x =>
          !decide (((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif)) := by
      congr 1; funext x
      by_cases h : ((kPlain x).toNat : ℝ) < (n : ℝ) - α_unif
      · simp [h, not_le.mpr h]
      · simp [h, not_lt.mp h]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hGoodProb := prob_union_bad_le (BitString.uniformList n)
    (fun x => x.length = n ∧
      condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
      rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
      rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
      ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
        ((rk tRun (encPair encBits encBits
          (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
          ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) + Real.logb 2 (tRun : ℝ))
    (fun x => (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))
    (by
      refine hSoI_unif.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (BitString.uniformList n).support
      · have hl := BitString.length_of_mem_support_uniformList hx
        simp only [eq_comm (a := true), decide_eq_true_eq]
        simp only [hl, true_and]
        exact le_rfl
      · have h0 : BitString.uniformList n x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
        simp [h0])
    hUnif_good
  let goodPred : BitString n → Prop := fun u =>
    let x := List.ofFn u
    condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
    ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
      Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
        f (List.ofFn z) = f x).card : ℕ) : ℝ) +
        (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
  have hlog_tRun : Nat.clog 2 (tRun + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := by
    let B := (C_P + 2) * (n + 2) ^ (d_f + 1)
    have hB1 : 1 ≤ B := by
      have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
      dsimp [B]; nlinarith
    have hM_B : M + 2 ≤ B := by
      have h1 : 1 ≤ (n + 2) ^ (d_f + 1) := Nat.one_le_pow _ _ (by omega)
      dsimp [B]; nlinarith
    have hBd1 : B ^ dTP ≤ B ^ (dTP + 1) := Nat.pow_le_pow_right hB1 (Nat.le_succ _)
    have hBd2 : M + 2 ≤ B ^ (dTP + 1) := hM_B.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
    have ht1 : tRun ≤ cTP * B ^ dTP := htPoly_n_bd M n hM_le_bd
    have hsum : tRun + M + 2 ≤ (cTP + 2) * B ^ (dTP + 1) := by nlinarith
    have hpow_B : (cTP + 2) * B ^ (dTP + 1) ≤
        2 ^ (Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2) +
          (dTP + 1) * (d_f + 1) * Nat.clog 2 (n + 2)) := by
      have h1 : cTP + 2 ≤ 2 ^ Nat.clog 2 (cTP + 2) := Nat.le_pow_clog (by omega) _
      have h2 : (C_P + 2) ^ (dTP + 1) ≤ (2 ^ Nat.clog 2 (C_P + 2)) ^ (dTP + 1) :=
        Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) _
      have h3 : ((n + 2) ^ (d_f + 1)) ^ (dTP + 1) ≤
          ((2 ^ Nat.clog 2 (n + 2)) ^ (d_f + 1)) ^ (dTP + 1) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by omega) _) _) _
      have hB_pow : B ^ (dTP + 1) =
          (C_P + 2) ^ (dTP + 1) * ((n + 2) ^ (d_f + 1)) ^ (dTP + 1) := by
        dsimp [B]; rw [Nat.mul_pow]
      have hpow_eq : (2 ^ Nat.clog 2 (C_P + 2)) ^ (dTP + 1) *
          ((2 ^ Nat.clog 2 (n + 2)) ^ (d_f + 1)) ^ (dTP + 1) =
          2 ^ ((dTP + 1) * Nat.clog 2 (C_P + 2)) *
            2 ^ ((dTP + 1) * (d_f + 1) * Nat.clog 2 (n + 2)) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]
        congr 1 <;> [ring_nf; (congr 1; ring)]
      rw [hB_pow]
      conv_rhs => rw [pow_add, pow_add, mul_assoc, ← hpow_eq]
      exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    have hcl := (Nat.clog_mono_right 2 (hsum.trans hpow_B)).trans
      ((Nat.clog_le_iff_le_pow (by omega)).mpr le_rfl)
    have hpos : 1 ≤ Nat.clog 2 (n + 2) + 1 := by omega
    let A1 := Nat.clog 2 (cTP + 2) + (dTP + 1) * Nat.clog 2 (C_P + 2)
    let A2 := (dTP + 1) * (d_f + 1)
    let L := Nat.clog 2 (n + 2)
    have hA1 : A1 ≤ A1 * (L + 1) := Nat.le_mul_of_pos_right A1 hpos
    have hA2 : A2 * L ≤ A2 * (L + 1) := Nat.mul_le_mul_left A2 (Nat.le_succ L)
    have hK : A1 + A2 * L + 1 ≤ K_log * (L + 1) := calc
      A1 + A2 * L + 1 ≤ A1 * (L + 1) + A2 * (L + 1) + 1 * (L + 1) := by omega
      _ = (A1 + A2 + 1) * (L + 1) := by ring
      _ = K_log * (L + 1) := rfl
    exact (Nat.add_le_add_right hcl 1).trans hK
  have hGood_of_both : ∀ x : List Bool,
      (x.length = n ∧
        condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
        rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
        rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
        ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
          ((rk tRun (encPair encBits encBits
            (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
            ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) + Real.logb 2 (tRun : ℝ)) →
      (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ) →
      condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
      ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
        Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
          f (List.ofFn z) = f x).card : ℕ) : ℝ) +
          (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
    intro x ⟨hxlen, hcond_ne, hrkP_ne, hrkY_ne, hsoi_x⟩ hkx
    refine ⟨hcond_ne, ?_⟩
    let x' := padBits M x
    let y' := padBits M (f x ++ [true])
    have hfx_len : (f x ++ [true]).length ≤ M := by
      have h1 := hP_len n x hxlen
      have h2 : P.eval n ≤ M := hPn_le
      simp only [List.length_append, List.length_singleton]
      omega
    let T0 := pL.eval n
    let T1 := pT1.eval M
    have hT0_le_M : T0 ≤ pL.eval M := hpL_mono hn_le_M
    have hT0_le_tRun : T0 ≤ tRun := by
      have : pL.eval M ≤ tRun := by simp only [tRun, tPoly, Polynomial.eval_add]; omega
      exact hT0_le_M.trans this
    have hrk_x : rk T0 x ≤ (n + cL : ℕ) := by
      have h1 := (condRKAt_mono_lam (show (2 / 3 : ℝ) ≤ 1 by norm_num) T0 x []).trans
        (hlen_rk x [] T0 (hpL_mono (by simp [hxlen])))
      simpa [rk_eq, rkAt_eq, hxlen] using h1
    have hpair1 : rk T1 (encPair encBits encBits (x, f x ++ [true])) ≤
        rk T0 x + (cPair * (Nat.clog 2 (T0 + n + 2) + 1) : ℕ) := by
      have hT1_ge : pPair.eval (T0 + x.length) ≤ T1 := by
        rw [hxlen]
        have harg : T0 + n ≤ pL.eval M + M := by dsimp only [T0]; omega
        simpa [T1, pT1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
          hpPair_mono harg
      simpa [hxlen] using hpair_fn T0 x T1 hT1_ge
    have hT1_le_tRun : T1 ≤ tRun := by
      have h1 : T1 + M + 1 ≤ pPadPair.eval (T1 + M) := hpPadPair_ge (T1 + M)
      have h2 : pPadPair.eval (T1 + M) = pT2.eval M := by
        simp [pT2, T1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      have h3 : pT2.eval M ≤ tRun := by simp only [tRun, tPoly, Polynomial.eval_add]; omega
      omega
    have hpad2 : rk tRun (encPair encBits encBits (x', y')) ≤
        rk T1 (encPair encBits encBits (x, f x ++ [true])) +
          (cPadPair * (Nat.clog 2 (T1 + M + 2) + 1) : ℕ) := by
      refine hpadPair_bd T1 tRun M x (f x ++ [true]) (hxlen.le.trans hn_le_M) hfx_len ?_
      have h2 : pPadPair.eval (T1 + M) = pT2.eval M := by
        simp [pT2, T1, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
      have h3 : pT2.eval M ≤ tRun := by simp only [tRun, tPoly, Polynomial.eval_add]; omega
      exact h2.le.trans h3
    have hlog_T0 : Nat.clog 2 (T0 + n + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hlog_tRun
    have hlog_T1 : Nat.clog 2 (T1 + M + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans hlog_tRun
    have hlog_fx : Nat.clog 2 ((f x).length + 2) + 1 ≤ K_log * (Nat.clog 2 (n + 2) + 1) := by
      have h1 : (f x).length + 2 ≤ tRun + M + 2 := by
        simp only [List.length_append, List.length_singleton] at hfx_len; omega
      exact (Nat.add_le_add_right (Nat.clog_mono_right 2 h1) 1).trans hlog_tRun
    have hpair_le : rk tRun (encPair encBits encBits (x', y')) ≤
        (n + cL + (cPair + cPadPair) * (K_log * (Nat.clog 2 (n + 2) + 1)) : ℕ) := by
      have h1 : rk T1 (encPair encBits encBits (x, f x ++ [true])) ≤
          (n + cL + cPair * (K_log * (Nat.clog 2 (n + 2) + 1)) : ℕ) := by
        refine hpair1.trans (add_le_add hrk_x (Nat.cast_le.mpr (Nat.mul_le_mul_left cPair hlog_T0))
          |>.trans_eq (by push_cast; rfl))
      have h2 := hpad2.trans (add_le_add h1 (Nat.cast_le.mpr
        (Nat.mul_le_mul_left cPadPair hlog_T1)))
      refine h2.trans_eq (by push_cast; ring)
    have hrkP_nat : (rk tRun (encPair encBits encBits (x', y'))).toNat ≤
        n + cL + (cPair + cPadPair) * (K_log * (Nat.clog 2 (n + 2) + 1)) := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hrkP_ne]
      exact hpair_le
    have hunp_y' : unpadTrue y' = f x :=
      unpadTrue_padBits_append_true (f x) M (by simpa using hfx_len)
    have hk_fx_le_y' : (kPlain (f x)).toNat ≤ (kPlain y').toNat + c_unp := by
      have h1 := hc_unp (Encodable.encode y')
      simpa [kPlain_toNat_eq_universal, Encodable.encodek, hunp_y'] using h1
    have hk_y'_rk : (kPlain y').toNat ≤ (rk tRun y').toNat + c_rk := by
      have h1 := hc_rk y' tRun
      rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat (kPlain_ne_top y'),
        ENat.natCast_toNat hrkY_ne]
      exact h1
    have hk_chain := hc_chain x (f x)
    have hk_pre := hc_pre n x hxlen
    have htRun_pos : (0 : ℝ) < (tRun : ℝ) := by
      have : 2 ≤ tRun := by simp only [tRun, tPoly, Polynomial.eval_add, Polynomial.eval_C]; omega
      positivity
    let L_r : ℝ := ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ)
    have hlog_tRun_r : Real.logb 2 (tRun : ℝ) ≤ (K_log : ℝ) * L_r := by
      have hpow : (tRun : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (tRun + M + 2) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (by omega : tRun ≤ tRun + M + 2).trans (Nat.le_pow_clog (by omega) _)
      have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) htRun_pos hpow
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlb
      have hk : ((Nat.clog 2 (tRun + M + 2) : ℕ) : ℝ) ≤ (K_log : ℝ) * L_r := by
        have hnat : Nat.clog 2 (tRun + M + 2) ≤ K_log * (Nat.clog 2 (n + 2) + 1) :=
          Nat.le_trans (Nat.le_succ _) hlog_tRun
        exact (Nat.cast_le (α := ℝ)).mpr hnat |>.trans_eq (by push_cast [L_r]; rfl)
      exact hlb.trans hk
    have h1_nn : (1 : ℝ) ≤ L_r := by
      dsimp only [L_r]
      exact_mod_cast Nat.le_add_left 1 (Nat.clog 2 (n + 2))
    have hα_bd : α_unif ≤ ((b_unif + 2 : ℕ) : ℝ) * L_r := by
      have h1 : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by
        have hpow : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast Nat.le_pow_clog (by omega) (n + 2)
        have hlb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlb
      have h1' : (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ (b_unif : ℝ) * L_r := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Nat.cast_nonneg _)
        exact Nat.cast_le.mpr (Nat.le_succ _)
      have h2 : (2 : ℝ) ≤ 2 * L_r := by linarith only [h1_nn]
      dsimp only [α_unif]
      calc (b_unif : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) + 2
          ≤ (b_unif : ℝ) * L_r + 2 * L_r := add_le_add h1' h2
        _ = ((b_unif + 2 : ℕ) : ℝ) * L_r := by push_cast; ring
    have hrkP_r : ((rk tRun (encPair encBits encBits (x', y'))).toNat : ℝ) ≤
        (n : ℝ) + (cL : ℝ) + ((cPair + cPadPair : ℕ) : ℝ) * ((K_log : ℝ) * L_r) :=
      Nat.cast_le (α := ℝ) |>.mpr hrkP_nat |>.trans_eq (by push_cast [L_r]; ring)
    have hk_fx_r : ((kPlain (f x)).toNat : ℝ) ≤
        ((rk tRun y').toNat : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) := by
      have hnat : (kPlain (f x)).toNat ≤ (rk tRun y').toNat + c_rk + c_unp :=
        hk_fx_le_y'.trans (Nat.add_le_add_right hk_y'_rk c_unp)
      exact (Nat.cast_le (α := ℝ)).mpr hnat |>.trans_eq (by push_cast; rfl)
    have hkx_chain_r : ((kPlain x).toNat : ℝ) ≤
        ((condKPlain x (f x)).toNat : ℝ) + ((kPlain (f x)).toNat : ℝ) +
          (c_chain : ℝ) * ((K_log : ℝ) * L_r) := by
      have hnat : (kPlain x).toNat ≤
          (condKPlain x (f x)).toNat + (kPlain (f x)).toNat +
            c_chain * (K_log * (Nat.clog 2 (n + 2) + 1)) :=
        hk_chain.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c_chain hlog_fx) _)
      exact (Nat.cast_le (α := ℝ)).mpr hnat |>.trans_eq (by push_cast [L_r]; ring)
    have hc_sum : ((cL + c_rk + c_unp + (cPadPair + cPair + c_chain + 1) * K_log + c_pre +
        b_unif + 2 : ℕ) : ℝ) * L_r ≤ (C_extra : ℝ) * L_r := by
      have h1 : cL + c_rk + c_unp + (cPadPair + cPair + c_chain + 1) * K_log + c_pre +
          b_unif + 2 ≤ C_extra := by dsimp [C_extra]; omega
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (Nat.cast_nonneg _)
    have hcL_le : (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ) ≤
        ((cL + c_rk + c_unp : ℕ) : ℝ) * L_r := by
      calc (cL : ℝ) + (c_rk : ℝ) + (c_unp : ℝ)
          = ((cL + c_rk + c_unp : ℕ) : ℝ) * 1 := by push_cast; ring
        _ ≤ ((cL + c_rk + c_unp : ℕ) : ℝ) * L_r :=
            mul_le_mul_of_nonneg_left h1_nn (Nat.cast_nonneg _)
    have h_comb : ((cL + c_rk + c_unp : ℕ) : ℝ) * L_r +
        ((cPair + cPadPair : ℕ) : ℝ) * ((K_log : ℝ) * L_r) +
        (c_chain : ℝ) * ((K_log : ℝ) * L_r) + (K_log : ℝ) * L_r +
        (c_pre : ℝ) * L_r + ((b_unif + 2 : ℕ) : ℝ) * L_r ≤
        (C_extra : ℝ) * L_r := by
      have heq : ((cL + c_rk + c_unp : ℕ) : ℝ) * L_r +
          ((cPair + cPadPair : ℕ) : ℝ) * ((K_log : ℝ) * L_r) +
          (c_chain : ℝ) * ((K_log : ℝ) * L_r) + (K_log : ℝ) * L_r +
          (c_pre : ℝ) * L_r + ((b_unif + 2 : ℕ) : ℝ) * L_r =
          ((cL + c_rk + c_unp + (cPadPair + cPair + c_chain + 1) * K_log + c_pre +
            b_unif + 2 : ℕ) : ℝ) * L_r := by
        push_cast; ring
      exact heq ▸ hc_sum
    have hk_pre' : ((condKPlain x (f x)).toNat : ℝ) ≤
        Real.logb 2 (((Finset.univ.filter fun z : BitString n =>
          f (List.ofFn z) = f x).card : ℕ) : ℝ) + (c_pre : ℝ) * L_r := hk_pre
    dsimp only [x', y'] at hrkP_r hk_fx_r
    linarith only [hkx, hsoi_x, hkx_chain_r, hk_pre', hk_fx_r, hrkP_r, hlog_tRun_r, hα_bd,
      hcL_le, h_comb]
  let := Classical.decPred goodPred
  let goodSet : Finset (BitString n) := Finset.univ.filter goodPred
  have hGoodCard : 2 ^ n ≤ 2 * goodSet.card := by
    have hhalf : (1 / 2 : ℝ) ≤
        (((BitString.uniformList n).map fun x =>
          decide ((x.length = n ∧
            condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
            rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
            rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
            ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
              ((rk tRun (encPair encBits encBits
                (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
                ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) +
                Real.logb 2 (tRun : ℝ)) ∧
            (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true).toReal := by
      linarith
    have hmap_le :
        (((BitString.uniformList n).map fun x =>
          decide ((x.length = n ∧
            condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
            rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
            rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
            ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
              ((rk tRun (encPair encBits encBits
                (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
                ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) +
                Real.logb 2 (tRun : ℝ)) ∧
            (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true).toReal ≤
          (goodSet.card : ℝ) / (2 : ℝ) ^ n := by
      have hmono :
          ((BitString.uniformList n).map fun x =>
            decide ((x.length = n ∧
              condRK tRun (padBits M x) (padBits M (f x ++ [true])) ≠ ⊤ ∧
              rk tRun (encPair encBits encBits (padBits M x, padBits M (f x ++ [true]))) ≠ ⊤ ∧
              rk tRun (padBits M (f x ++ [true])) ≠ ⊤ ∧
              ((condRK tRun (padBits M x) (padBits M (f x ++ [true]))).toNat : ℝ) ≤
                ((rk tRun (encPair encBits encBits
                  (padBits M x, padBits M (f x ++ [true])))).toNat : ℝ) -
                  ((rk tRun (padBits M (f x ++ [true]))).toNat : ℝ) +
                  Real.logb 2 (tRun : ℝ)) ∧
              (n : ℝ) - α_unif ≤ ((kPlain x).toNat : ℝ))) true ≤
          ((PMF.uniformOfFintype (BitString n)).map fun u => decide (goodPred u)) true := by
        rw [BitString.uniformList, PMF.map_comp, PMF.map_apply, PMF.map_apply]
        refine tsum_le_tsum (fun u => ?_)
        simp only [Function.comp_def, eq_comm (a := true), decide_eq_true_eq]
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hGood_of_both (List.ofFn u) h1.1 h1.2) h2
        · exact bot_le
        · exact le_rfl
      have hto := (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hmono)
      have hcard_eq :
          (((PMF.uniformOfFintype (BitString n)).map fun u =>
            decide (goodPred u)) true).toReal = (goodSet.card : ℝ) / (2 : ℝ) ^ n := by
        rw [PMF.map_apply, tsum_fintype]
        simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
        rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp)]
        have hsum_filt :
            ∑ u : BitString n, (if true = decide (goodPred u) then
              (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) else 0).toReal =
            ∑ u ∈ goodSet, (1 / (2 : ℝ) ^ n) := by
          have hif : ∀ u : BitString n,
              (if true = decide (goodPred u) then (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹) else 0).toReal =
              if u ∈ goodSet then (1 / (2 : ℝ) ^ n) else 0 := fun u => by
            by_cases hu : goodPred u
            · simp [hu, goodSet, ENNReal.toReal_inv, one_div]
            · simp [hu, goodSet]
          simp only [hif, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsum_filt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact hto.trans_eq hcard_eq
    have hdiv : (1 / 2 : ℝ) ≤ (goodSet.card : ℝ) / (2 : ℝ) ^ n := hhalf.trans hmap_le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ n ≤ 2 * (goodSet.card : ℝ) := by
      have := (div_le_div_iff₀ (by norm_num) hpow_pos).mp hdiv
      linarith
    exact_mod_cast hmul
  -- Lower bound `inversionGame f A n` by grouping `u : BitString n` by `y = f (List.ofFn u)`.
  let imgF : BitString n → List Bool := fun z => f (List.ofFn z)
  let Y_img : Finset (List Bool) := Finset.univ.image imgF
  let F_y : List Bool → Finset (BitString n) := fun y => Finset.univ.filter fun z => imgF z = y
  let S_y : List Bool → Finset (BitString n) := fun y => goodSet.filter fun z => imgF z = y
  have hpoint_lb : ∀ y : List Bool, ∀ v ∈ S_y y,
      (1 : ℝ) / ((C_tot : ℝ) / 2 * (n : ℝ) ^ (2 * (d_f + 1) + C_extra) *
        ((F_y y).card : ℝ)) ≤ (ProbComp.eval (A n y) (List.ofFn v)).toReal := by
    intro y v hv
    simp only [S_y, goodSet, Finset.mem_filter, Finset.mem_univ, true_and, imgF] at hv
    obtain ⟨⟨hcond_ne, hcond_le⟩, hfy⟩ := hv
    let x := List.ofFn v
    have hxlen : x.length = n := List.length_ofFn
    let y' := padBits M (y ++ [true])
    have hy' : y' = padBits M (f x ++ [true]) := by simp [y', x, hfy]
    let k_v := (condRK tRun (padBits M x) y').toNat
    have hk_ne' : condRK tRun (padBits M x) y' ≠ ⊤ := by simpa [hy'] using hcond_ne
    have hcond_self : condRKAt (2 / 3) tRun (padBits M x) y' ≤ (k_v : ℕ∞) := by
      change condRK tRun (padBits M x) y' ≤ _
      rw [ENat.natCast_toNat hk_ne']
    obtain ⟨p_v, hp_len, hp_prob⟩ := (condRKAt_le_natCast_iff.mp hcond_self)
    have hFy_pos : 1 ≤ (F_y y).card := Finset.card_pos.mpr ⟨v, by simp [F_y, imgF, hfy]⟩
    have hFy_le : (F_y y).card ≤ 2 ^ n := by
      calc (F_y y).card ≤ (Finset.univ : Finset (BitString n)).card := Finset.card_le_univ _
        _ = 2 ^ n := by simp
    have hk_le_s : k_v ≤ sMaxFn n := by
      have hlog_F : Real.logb 2 (((F_y y).card : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hle : (((F_y y).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hFy_le
        have hpos : (0 : ℝ) < (F_y y).card := by exact_mod_cast hFy_pos
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
      have hclog_n : Nat.clog 2 (n + 2) + 1 ≤ n + 2 := clog_add_two_le n
      have hk_r : (k_v : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
          (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
        simpa [k_v, y', x, F_y, imgF, hfy] using hcond_le
      have hk_r2 : (k_v : ℝ) ≤ ((n + C_extra * (n + 2) : ℕ) : ℝ) := by
        have h3 : ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hclog_n
        have hmul : (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) ≤
            (C_extra : ℝ) * ((n + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        calc (k_v : ℝ)
            ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
                (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := hk_r
          _ ≤ (n : ℝ) + (C_extra : ℝ) * ((n + 2 : ℕ) : ℝ) := add_le_add hlog_F hmul
          _ = ((n + C_extra * (n + 2) : ℕ) : ℝ) := by push_cast; ring
      have hk_nat : k_v ≤ n + C_extra * (n + 2) := Nat.cast_le.mp hk_r2
      have h1 : n + C_extra * (n + 2) ≤ (C_extra + 2) * (n + 2) := by
        calc n + C_extra * (n + 2)
            ≤ 2 * (n + 2) + C_extra * (n + 2) := by omega
          _ = (C_extra + 2) * (n + 2) := by ring
      have h2 : (C_extra + 2) * (n + 2) ≤ sMaxFn n := by
        refine Nat.mul_le_mul_left _ ?_
        dsimp [MmaxFn]
        exact (Nat.succ_le_of_lt (hP_gt (n + 1))).trans (Nat.le_add_right _ 2)
      exact hk_nat.trans (h1.trans h2)
    have hs_lt : p_v.length < sMaxFn n + 1 := Nat.lt_succ_of_le (hp_len.trans hk_le_s)
    have hM_lt' : M < MmaxFn n + 1 := Nat.lt_succ_of_le hM_le_max
    have hA_enn :
        ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) M *
          ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length *
          BitString.uniformList p_v.length p_v *
          ((BitString.uniformList tRun).map fun coins =>
            decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true ≤
        ProbComp.eval (A n y) x :=
      eval_inverter_lower_bound MmaxFn sMaxFn (fun m => tPoly.eval m) n M y p_v x hxlen
    have hA_real := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hA_enn
    repeat rw [ENNReal.toReal_mul] at hA_real
    have hM_prob := le_eval_sampleBoundedIndex hM_lt'
    have hs_prob := le_eval_sampleBoundedIndex hs_lt
    have hp_prob_unif : ((BitString.uniformList p_v.length p_v).toReal) =
        1 / ((2 : ℝ) ^ p_v.length) := by
      have h1 : BitString.uniformList p_v.length p_v = 1 / ((2 : ℝ≥0∞) ^ p_v.length) := by
        let u0 := BitString.ofList p_v.length p_v
        have hu0 : p_v = List.ofFn u0 := (BitString.ofFn_ofList rfl).symm
        rw [BitString.uniformList, PMF.map_apply, tsum_eq_single u0]
        · simp only [← hu0, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div]
        · intro u hu
          have hne : p_v ≠ List.ofFn u := fun heq =>
            hu (List.ofFn_injective (hu0.symm.trans heq)).symm
          simp only [hne, ↓reduceIte]
      rw [h1, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have hrand_ge : (2 / 3 : ℝ) ≤
        (((BitString.uniformList tRun).map fun coins =>
          decide (condRandRunFor p_v y' coins tRun = some (padBits M x))) true).toReal := by
      simpa [randProb_eq] using hp_prob
    have h2pv_le : (2 : ℝ) ^ p_v.length ≤
        ((F_y y).card : ℝ) * (2 : ℝ) ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) := by
      have hp_r : (p_v.length : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
          ((C_extra * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) := by
        have h1 : (p_v.length : ℝ) ≤ (k_v : ℝ) := Nat.cast_le.mpr hp_len
        have h2 : (k_v : ℝ) ≤ Real.logb 2 (((F_y y).card : ℕ) : ℝ) +
            (C_extra : ℝ) * ((Nat.clog 2 (n + 2) + 1 : ℕ) : ℝ) := by
          simpa [k_v, y', x, F_y, imgF, hfy] using hcond_le
        push_cast at h2 ⊢; exact h1.trans h2
      have hrp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp_r
      rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_natCast,
        Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hFy_pos)] at hrp
      exact hrp
    have hC_M_bd : 2 * ((MmaxFn n + 1 + 1 : ℕ) : ℝ) ≤ (C_M : ℝ) * (n : ℝ) ^ (d_f + 1) := by
      have h1 : MmaxFn n + 2 ≤ C_P * (n + 2) ^ (d_f + 1) + 2 :=
        Nat.add_le_add_right (hP_succ_le n) 2
      have h2 : (n + 2) ^ (d_f + 1) ≤ (3 * n) ^ (d_f + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have h3 : (3 * n) ^ (d_f + 1) = 3 ^ (d_f + 1) * n ^ (d_f + 1) := Nat.mul_pow 3 n _
      have h4 : 1 ≤ n ^ (d_f + 1) := Nat.one_le_pow _ _ hn1
      have hnat : 2 * (MmaxFn n + 1 + 1) ≤ C_M * n ^ (d_f + 1) := calc
        2 * (MmaxFn n + 1 + 1) = 2 * (MmaxFn n + 2) := by ring
        _ ≤ 2 * (C_P * (n + 2) ^ (d_f + 1) + 2) := Nat.mul_le_mul_left 2 h1
        _ ≤ 2 * (C_P * (3 ^ (d_f + 1) * n ^ (d_f + 1)) + 2 * n ^ (d_f + 1)) := by
            refine Nat.mul_le_mul_left 2 (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 h4))
            exact Nat.mul_le_mul_left C_P (h3 ▸ h2)
        _ = C_M * n ^ (d_f + 1) := by dsimp [C_M]; ring
      have hcast : ((2 * (MmaxFn n + 1 + 1) : ℕ) : ℝ) ≤ ((C_M * n ^ (d_f + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hC_s_bd : 2 * ((sMaxFn n + 1 + 1 : ℕ) : ℝ) ≤ (C_s : ℝ) * (n : ℝ) ^ (d_f + 1) := by
      have h_a : MmaxFn n + 2 ≤ C_P * (n + 2) ^ (d_f + 1) + 2 :=
        Nat.add_le_add_right (hP_succ_le n) 2
      have h_b : (n + 2) ^ (d_f + 1) ≤ 3 ^ (d_f + 1) * n ^ (d_f + 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have h_c : 1 ≤ n ^ (d_f + 1) := Nat.one_le_pow _ _ hn1
      have h1 : MmaxFn n + 2 ≤ (C_P * 3 ^ (d_f + 1) + 2) * n ^ (d_f + 1) := calc
        MmaxFn n + 2 ≤ C_P * (n + 2) ^ (d_f + 1) + 2 := h_a
        _ ≤ C_P * (3 ^ (d_f + 1) * n ^ (d_f + 1)) + 2 * n ^ (d_f + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left C_P h_b) (Nat.mul_le_mul_left 2 h_c)
        _ = (C_P * 3 ^ (d_f + 1) + 2) * n ^ (d_f + 1) := by ring
      have hnat : 2 * (sMaxFn n + 1 + 1) ≤ C_s * n ^ (d_f + 1) := calc
        2 * (sMaxFn n + 1 + 1) = 2 * ((C_extra + 2) * (MmaxFn n + 2) + 2) := by
            dsimp [sMaxFn]
        _ ≤ 2 * ((C_extra + 2) * ((C_P * 3 ^ (d_f + 1) + 2) * n ^ (d_f + 1)) +
              2 * n ^ (d_f + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_left _ h1)
              (Nat.mul_le_mul_left 2 h_c))
        _ = C_s * n ^ (d_f + 1) := by dsimp [C_s]; ring
      have hcast : ((2 * (sMaxFn n + 1 + 1) : ℕ) : ℝ) ≤ ((C_s * n ^ (d_f + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have h12_bd : (2 : ℝ) ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) ≤
        ((12 : ℝ) ^ C_extra) * (n : ℝ) ^ C_extra := by
      have hnat : 2 ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) ≤ (12 * n) ^ C_extra := by
        rw [mul_comm C_extra _, pow_mul]
        exact Nat.pow_le_pow_left (two_pow_clog_add_two_le n hn2) C_extra
      rw [Nat.mul_pow] at hnat
      have hcast : ((2 ^ (C_extra * (Nat.clog 2 (n + 2) + 1)) : ℕ) : ℝ) ≤
          ((12 ^ C_extra * n ^ C_extra : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hMmax_pos : (0 : ℝ) < 2 * ((MmaxFn n + 1 + 1 : ℕ) : ℝ) := by
      have : 1 ≤ MmaxFn n + 1 + 1 := Nat.le_add_left 1 _
      have : (1 : ℝ) ≤ (MmaxFn n + 1 + 1 : ℕ) := Nat.one_le_cast.mpr this
      linarith
    have hsMax_pos : (0 : ℝ) < 2 * ((sMaxFn n + 1 + 1 : ℕ) : ℝ) := by
      have : 1 ≤ sMaxFn n + 1 + 1 := Nat.le_add_left 1 _
      have : (1 : ℝ) ≤ (sMaxFn n + 1 + 1 : ℕ) := Nat.one_le_cast.mpr this
      linarith
    have hFy_pos_r : (0 : ℝ) < ((F_y y).card : ℝ) := Nat.cast_pos.mpr hFy_pos
    have h2pv_pos : (0 : ℝ) < (2 : ℝ) ^ p_v.length := by positivity
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hM_inv : 1 / ((C_M : ℝ) * (n : ℝ) ^ (d_f + 1)) ≤
        (ProbComp.eval (ProbComp.sampleBoundedIndex (MmaxFn n + 1)) M).toReal :=
      le_trans (one_div_le_one_div_of_le hMmax_pos hC_M_bd) hM_prob
    have hs_inv : 1 / ((C_s : ℝ) * (n : ℝ) ^ (d_f + 1)) ≤
        (ProbComp.eval (ProbComp.sampleBoundedIndex (sMaxFn n + 1)) p_v.length).toReal :=
      le_trans (one_div_le_one_div_of_le hsMax_pos hC_s_bd) hs_prob
    have hp_inv : 1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra)) ≤
        (BitString.uniformList p_v.length p_v).toReal := by
      rw [hp_prob_unif]
      refine one_div_le_one_div_of_le h2pv_pos ?_
      exact h2pv_le.trans (mul_le_mul_of_nonneg_left h12_bd (Nat.cast_nonneg _))
    have hCM_nn : (0 : ℝ) ≤ 1 / ((C_M : ℝ) * (n : ℝ) ^ (d_f + 1)) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hCs_nn : (0 : ℝ) ≤ 1 / ((C_s : ℝ) * (n : ℝ) ^ (d_f + 1)) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
    have hp_nn : (0 : ℝ) ≤ 1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra)) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (Nat.cast_nonneg _) _)))
    have hprod_le :
        (1 / ((C_M : ℝ) * (n : ℝ) ^ (d_f + 1))) *
          (1 / ((C_s : ℝ) * (n : ℝ) ^ (d_f + 1))) *
          (1 / (((F_y y).card : ℝ) * ((12 : ℝ) ^ C_extra * (n : ℝ) ^ C_extra))) *
          (2 / 3 : ℝ) ≤ (ProbComp.eval (A n y) x).toReal := by
      refine le_trans ?_ hA_real
      refine mul_le_mul
        (mul_le_mul (mul_le_mul hM_inv hs_inv hCs_nn ENNReal.toReal_nonneg)
          hp_inv hp_nn (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        hrand_ge (by norm_num)
        (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    refine le_trans (le_of_eq ?_) hprod_le
    have hCM_ne : (C_M : ℝ) ≠ 0 := by
      have : 1 ≤ C_M := by dsimp [C_M]; omega
      exact_mod_cast (by omega : C_M ≠ 0)
    have hCs_ne : (C_s : ℝ) ≠ 0 := by
      have : 1 ≤ C_s := by dsimp [C_s]; omega
      exact_mod_cast (by omega : C_s ≠ 0)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos_r.ne'
    have hFy_ne : ((F_y y).card : ℝ) ≠ 0 := hFy_pos_r.ne'
    have hCtot_eq : (C_tot : ℝ) / 2 = (3 / 2 : ℝ) * (C_M : ℝ) * (C_s : ℝ) * (12 : ℝ) ^ C_extra := by
      dsimp [C_tot]; push_cast; ring
    rw [hCtot_eq, show (n : ℝ) ^ (2 * (d_f + 1) + C_extra) =
      ((n : ℝ) ^ (d_f + 1)) ^ 2 * (n : ℝ) ^ C_extra by
        rw [pow_add, mul_comm 2 (d_f + 1), pow_mul]]
    field_simp [hCM_ne, hCs_ne, hn_ne, hFy_ne]
  have hdenom_pos : (0 : ℝ) < (C_tot : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra) := by
    dsimp [C_tot, C_M, C_s]; positivity
  have hsucc_lb : (1 : ℝ) / ((C_tot : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra)) ≤
      (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ) :=
    succProbability_ge_of_goodSet f A n goodSet
      ((C_tot : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra)) hdenom_pos hGoodCard
      (fun y v hv => by simpa only [div_mul_eq_mul_div] using hpoint_lb y v hv)
  have hpow_eq : (n : ℝ) ^ polyDeg = (n : ℝ) ^ (2 * (d_f + 1) + C_extra) * (n : ℝ) := by
    dsimp [polyDeg]; rw [pow_succ]
  have hC_le : (C_tot : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : C_tot ≤ n)
  have hfrac_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ polyDeg *
      (1 / ((C_tot : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra))) := by
    rw [hpow_eq, mul_one_div, one_le_div hdenom_pos]
    calc (C_tot : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra)
        ≤ (n : ℝ) * (n : ℝ) ^ (2 * (d_f + 1) + C_extra) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (n : ℝ) ^ (2 * (d_f + 1) + C_extra) * (n : ℝ) := mul_comm _ _
  have hcontra : (1 : ℝ) ≤ (n : ℝ) ^ polyDeg *
      (Game.succProbability (ProbComp.eval (inversionGame f A n)) : ℝ) :=
    hfrac_ge1.trans (mul_le_mul_of_nonneg_left hsucc_lb (by positivity))
  linarith [hN₀ n hnN0]

/-! ### Main Theorem `t:OWF-io` (`main.tex:177`) -/

/-- **Theorem (`t:OWF-io`, `main.tex:177`)**:
The non-existence of standard (a.e.) one-way functions is equivalent to infinitely-often
average-case symmetry of information for `rK^t`, infinitely-often average-case conditional coding
for `rK^t`, and infinitely-often average-case efficient conditional coding for `rK^t`. -/
theorem thm_OWF_io :
    List.TFAE
      [¬ ∃ F : List Bool → List Bool, OneWay F,
       IOAvgSoI,
       IOAvgCoding,
       IOAvgEfficientCoding] := by
  tfae_have 1 → 4 := fun hnoOWF _ hD q hq => by
    obtain ⟨p, ProgEnc, hp_ge, _, hPPT, hfreq⟩ := thm_optimalCodingIO hnoOWF hD hq
    exact ⟨p, ProgEnc, hp_ge, hPPT, hfreq⟩
  tfae_have 4 → 3 := fun hEff _ hD q hq => by
    obtain ⟨p, _, hp_ge, _, hfreq⟩ := hEff hD q hq
    exact ⟨p, hp_ge, hfreq.mono fun n hn => hn.1⟩
  tfae_have 3 → 2 := lemma_avgCodingToSoI_io
  tfae_have 2 → 1 := lemma_avgSoIToNoOWF_io
  tfae_finish

end Papers.arxiv_2409_12744
