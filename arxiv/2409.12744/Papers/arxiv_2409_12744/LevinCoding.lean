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

public import Papers.arxiv_2409_12744.Preliminaries
import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Computability.Kolmogorov.MartinLof
import CslibFrontier.Computability.Kolmogorov.Partrec
import CslibFrontier.Computability.Kolmogorov.PrefixFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.Primrec.List

/-!
# Levin Coding Theorems (`t:coding`, Section 2 of arXiv:2409.12744)

Formalizes Theorem `t:coding` (`sec_preliminaries.tex:23`) and its computable-pair-distribution
corollaries (conditional, joint, and second-marginal coding bounds) used in Section 4.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Computability helper lemmas -/

private lemma primrec_pow2 : Primrec (fun n : ℕ => 2 ^ n) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
  refine (Primrec.nat_rec₁ 1 hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, pow_succ']

private lemma computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)) := by
    have ha : Computable (fun q : α × (ℕ × σ) => q.1) := Computable.fst
    have hi : Computable (fun q : α × (ℕ × σ) => q.2.1) := Computable.fst.comp Computable.snd
    have hs : Computable (fun q : α × (ℕ × σ) => q.2.2) := Computable.snd.comp Computable.snd
    have hget : Computable (fun q : α × (ℕ × σ) => (f q.1)[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp (hf.comp ha) hi
    have hsome : Computable₂ (fun (q : α × (ℕ × σ)) (b : β) => h q.1 (q.2.2, b)) :=
      hh.comp (ha.comp Computable.fst) (Computable.pair (hs.comp Computable.fst) Computable.snd)
    exact Computable.option_casesOn hget hs hsome
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a)
        (fun i s => Option.casesOn ((f a)[i]?) s (fun b => h a (s, b))) k =
      ((f a).take k).foldl (fun s b => h a (s, b)) (g a) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < (f a).length := by omega
      simp only [ih (Nat.le_of_lt hlt), List.getElem?_eq_getElem hlt,
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa [List.take_length] using htake (f a).length le_rfl

private def ratAdd (u v : ℕ × ℕ) : ℕ × ℕ :=
  (u.1 * v.2 + v.1 * u.2, u.2 * v.2)

private lemma ratAdd_pos {u v : ℕ × ℕ} (hu : 0 < u.2) (hv : 0 < v.2) : 0 < (ratAdd u v).2 :=
  Nat.mul_pos hu hv

private lemma ratAdd_val {u v : ℕ × ℕ} (hu : 0 < u.2) (hv : 0 < v.2) :
    ((ratAdd u v).1 : ℝ) / ((ratAdd u v).2 : ℝ) =
      (u.1 : ℝ) / (u.2 : ℝ) + (v.1 : ℝ) / (v.2 : ℝ) := by
  have hu' : (u.2 : ℝ) ≠ 0 := by positivity
  have hv' : (v.2 : ℝ) ≠ 0 := by positivity
  simp only [ratAdd, Nat.cast_add, Nat.cast_mul]
  field_simp [hu', hv']

private lemma computable_ratAdd : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => ratAdd p.1 p.2) := by
  have h11 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Computable.fst.comp Computable.fst
  have h12 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Computable.snd.comp Computable.fst
  have h21 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Computable.fst.comp Computable.snd
  have h22 : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
  exact Computable.pair
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp h11 h22)
      (Primrec.nat_mul.to_comp.comp h21 h12))
    (Primrec.nat_mul.to_comp.comp h12 h22)

private def allBitsList : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitsList n).map (false :: ·) ++ (allBitsList n).map (true :: ·)

private lemma mem_allBitsList_iff {n : ℕ} {x : List Bool} :
    x ∈ allBitsList n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [allBitsList]
  | succ n ih =>
    simp only [allBitsList, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      cases x with
      | nil => simp at hlen
      | cons b u =>
        have hu : u ∈ allBitsList n := ih.mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

private lemma nodup_allBitsList (n : ℕ) : (allBitsList n).Nodup := by
  induction n with
  | zero => simp [allBitsList]
  | succ n ih =>
    simp only [allBitsList, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), fun a ha b hb => ?_⟩
    rcases List.mem_map.mp ha with ⟨u, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
    simp

private lemma length_allBitsList (n : ℕ) : (allBitsList n).length = 2 ^ n := by
  induction n with
  | zero => simp [allBitsList]
  | succ n ih =>
    simp only [allBitsList, List.length_append, List.length_map, ih, pow_succ]
    omega

private lemma primrec_allBitsList : Primrec allBitsList := by
  have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.2.map (false :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
  have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.2.map (true :: ·)) :=
    Primrec.list_map Primrec.snd
      (Primrec.to₂ (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : List (List Bool)) =>
      acc.map (false :: ·) ++ acc.map (true :: ·)) :=
    Primrec.to₂ (Primrec.list_append.comp hmapF hmapT)
  refine (Primrec.nat_rec₁ [[]] hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [allBitsList, ih]

private def bitsVal (q : List Bool) : ℕ :=
  q.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private lemma computable_bitsVal : Computable bitsVal := by
  have hstep : Computable₂ fun (_ : List Bool) (p : ℕ × Bool) =>
      2 * p.1 + if p.2 then 1 else 0 := by
    have hacc : Computable (fun q : List Bool × (ℕ × Bool) => q.2.1) :=
      Computable.fst.comp Computable.snd
    have hb : Computable (fun q : List Bool × (ℕ × Bool) => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hbit : Computable (fun q : List Bool × (ℕ × Bool) => if q.2.2 then 1 else 0) :=
      (Computable.cond hb (Computable.const 1) (Computable.const 0)).of_eq fun q => by
        cases q.2.2 <;> rfl
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hacc) hbit
  exact computable_list_foldl Computable.id (Computable.const 0) hstep

/-! ### Section 1: Levin coding theorem (`t:coding`, `sec_preliminaries.tex:23`) -/

/-- `kPlain x ≤ universalPrefixBits.complexity x + c` (every prefix-free program is a plain
program). -/
private theorem exists_kPlain_le_universalPrefixBits_add :
    ∃ c : ℕ, ∀ x : List Bool, kPlain x ≤ universalPrefixBits.complexity x + c := by
  obtain ⟨eval, heval, hprod⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  have hpart : Partrec (fun p : List Bool => (eval p).map Encodable.encode) :=
    heval.map (Computable.encode.comp Computable.snd)
  obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hpart
  refine ⟨c, fun x => ?_⟩
  have hne : universalPrefixBits.ecomplexity x ≠ ⊤ :=
    DescriptionMethod.ecomplexity_universalPrefixBits_ne_top x
  obtain ⟨p, hp_prod, hp_len⟩ :=
    DescriptionMethod.exists_length_eq_ecomplexity (M := universalPrefixBits) (x := x) hne
  have hmem : Encodable.encode x ∈ (eval p).map Encodable.encode :=
    Part.mem_map Encodable.encode ((hprod p x).mp hp_prod)
  have hle := hc p (Encodable.encode x) hmem
  simpa [kPlain_eq, hp_len] using hle

/-- Helper for cross-multiplied inequality check in `isLowerSemicomputable_of_approx`. -/
private def approxCheck (f : List Bool → ℕ → ℕ × ℕ) (p : (List Bool × ℕ × ℕ) × ℕ) : Bool :=
  let v := f p.1.1 p.2
  decide (p.1.2.1 * (p.2 + 1) * (v.2 + 1) + (p.1.2.2 + 1) * (v.2 + 1) <
    v.1 * (p.1.2.2 + 1) * (p.2 + 1))

private lemma computable_approxCheck {f : List Bool → ℕ → ℕ × ℕ}
    (hf : Computable (fun a : List Bool × ℕ => f a.1 a.2)) :
    Computable (approxCheck f) := by
  have hx : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have ha : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hb : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hm : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.2) := Computable.snd
  have hv : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => f p.1.1 p.2) :=
    (hf.comp (Computable.pair hx hm)).of_eq fun _ => rfl
  have hv1 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => (f p.1.1 p.2).1) :=
    Computable.fst.comp hv
  have hv2 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => (f p.1.1 p.2).2) :=
    Computable.snd.comp hv
  have hm1 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.2 + 1) :=
    Primrec.succ.to_comp.comp hm
  have hb1 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => p.1.2.2 + 1) :=
    Primrec.succ.to_comp.comp hb
  have hv21 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ => (f p.1.1 p.2).2 + 1) :=
    Primrec.succ.to_comp.comp hv2
  have hlhs1 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ =>
      p.1.2.1 * (p.2 + 1) * ((f p.1.1 p.2).2 + 1)) :=
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp ha hm1) hv21).of_eq fun _ => rfl
  have hlhs2 : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ =>
      (p.1.2.2 + 1) * ((f p.1.1 p.2).2 + 1)) :=
    (Primrec.nat_mul.to_comp.comp hb1 hv21).of_eq fun _ => rfl
  have hlhs : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ =>
      p.1.2.1 * (p.2 + 1) * ((f p.1.1 p.2).2 + 1) +
        (p.1.2.2 + 1) * ((f p.1.1 p.2).2 + 1)) :=
    (Primrec.nat_add.to_comp.comp hlhs1 hlhs2).of_eq fun _ => rfl
  have hrhs : Computable (fun p : (List Bool × ℕ × ℕ) × ℕ =>
      (f p.1.1 p.2).1 * (p.1.2.2 + 1) * (p.2 + 1)) :=
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp hv1 hb1) hm1).of_eq fun _ => rfl
  have hlt2 : Computable₂ (fun u v : ℕ => decide (u < v)) :=
    (PrimrecPred.decide Primrec.nat_lt).to_comp
  exact (hlt2.comp hlhs hrhs).of_eq fun _ => rfl

/-- A computable rational approximation to a real-valued `μ : List Bool → ℝ` makes `μ` lower
semicomputable (`IsLowerSemicomputable`). -/
private theorem isLowerSemicomputable_of_approx {μ : List Bool → ℝ}
    {f : List Bool → ℕ → ℕ × ℕ}
    (hf : Computable (fun a : List Bool × ℕ => f a.1 a.2))
    (happrox : ∀ x m, |ratOfPair (f x m) - μ x| ≤ 1 / ((m + 1 : ℕ) : ℝ)) :
    IsLowerSemicomputable μ := by
  have hcheck_comp : Computable (approxCheck f) := computable_approxCheck hf
  have hiff : ∀ p : List Bool × ℕ × ℕ,
      (p.2.1 : ℝ) / ((p.2.2 + 1 : ℕ) : ℝ) < μ p.1 ↔ ∃ m : ℕ, approxCheck f (p, m) = true := by
    intro ⟨x, a, b⟩
    constructor
    · intro hlt
      have hgap : 0 < μ x - (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by linarith
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / (μ x - (a : ℝ) / ((b + 1 : ℕ) : ℝ)))
      refine ⟨m, ?_⟩
      simp only [approxCheck, decide_eq_true_eq]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hv_pos : (0 : ℝ) < (((f x m).2 + 1 : ℕ) : ℝ) := by positivity
      have h2m : 2 / ((m + 1 : ℕ) : ℝ) < μ x - (a : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hm_pos]
        have h1 : 2 < (μ x - (a : ℝ) / ((b + 1 : ℕ) : ℝ)) * (m : ℝ) := by
          have := (div_lt_iff₀ hgap).mp hm; linarith
        have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have happ := (abs_sub_le_iff.mp (happrox x m)).2
      have htwo : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) =
          1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by ring
      have hreal : (a : ℝ) / ((b + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) <
          ratOfPair (f x m) := by linarith
      rw [ratOfPair_eq] at hreal
      have hmul : ((a : ℝ) / ((b + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ)) *
            (((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ)) <
          (((f x m).1 : ℝ) / (((f x m).2 + 1 : ℕ) : ℝ)) *
            (((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hreal (by positivity)
      have hcross : (a : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ) +
          ((b + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ) <
          ((f x m).1 : ℝ) * ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        field_simp [hb_pos.ne', hm_pos.ne', hv_pos.ne'] at hmul
        linarith
      exact_mod_cast hcross
    · rintro ⟨m, hm⟩
      simp only [approxCheck, decide_eq_true_eq] at hm
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hb_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
      have hv_pos : (0 : ℝ) < (((f x m).2 + 1 : ℕ) : ℝ) := by positivity
      have hcross : (a : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ) +
          ((b + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ) <
          ((f x m).1 : ℝ) * ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
      have hreal : (a : ℝ) / ((b + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) <
          ratOfPair (f x m) := by
        rw [ratOfPair_eq]
        have hdiv : ((a : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ) +
            ((b + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ)) /
            (((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ)) <
            (((f x m).1 : ℝ) * ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) /
            (((b + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (((f x m).2 + 1 : ℕ) : ℝ)) :=
          div_lt_div_of_pos_right hcross (by positivity)
        field_simp [hb_pos.ne', hm_pos.ne', hv_pos.ne'] at hdiv ⊢
        linarith
      have happ := (abs_sub_le_iff.mp (happrox x m)).1
      linarith
  change REPred fun p : List Bool × ℕ × ℕ => (p.2.1 : ℝ) / ((p.2.2 + 1 : ℕ) : ℝ) < μ p.1
  have hre : REPred fun p : List Bool × ℕ × ℕ => ∃ m : ℕ, approxCheck f (p, m) = true := by
    have hpart : Partrec (fun p : List Bool × ℕ × ℕ =>
        Nat.rfind fun m => Part.some (approxCheck f (p, m))) :=
      Partrec.rfind hcheck_comp.partrec
    have hdom : REPred fun p : List Bool × ℕ × ℕ =>
        (Nat.rfind fun m => Part.some (approxCheck f (p, m))).Dom := hpart.dom_re
    have heq : (fun p : List Bool × ℕ × ℕ =>
          (Nat.rfind fun m => Part.some (approxCheck f (p, m))).Dom) =
        (fun p : List Bool × ℕ × ℕ => ∃ m : ℕ, approxCheck f (p, m) = true) := by
      funext p
      apply propext
      constructor
      · intro h
        obtain ⟨m, hm, _⟩ := Nat.rfind_dom.mp h
        exact ⟨m, (Part.mem_some_iff.mp hm).symm⟩
      · rintro ⟨m, hm⟩
        exact Nat.rfind_dom.mpr ⟨m, Part.mem_some_iff.mpr hm.symm, fun _ => Part.some_dom _⟩
    rwa [heq] at hdom
  simpa only [hiff] using hre

/-- **Theorem (`t:coding`, `sec_preliminaries.tex:23`)**: Levin's coding theorem for computable
distributions over binary strings. -/
theorem levin_coding_computable {E : PMF (List Bool)}
    {f : List Bool → ℕ → ℕ × ℕ}
    (hf : Computable (fun a : List Bool × ℕ => f a.1 a.2))
    (happrox : ∀ x m, |ratOfPair (f x m) - (E x).toReal| ≤ 1 / ((m + 1 : ℕ) : ℝ)) :
    ∃ c : ℕ, ∀ x ∈ E.support,
      ((kPlain x).toNat : ℝ) ≤ -Real.logb 2 (E x).toReal + c := by
  have hnonneg : ∀ x, 0 ≤ (E x).toReal := fun _ => ENNReal.toReal_nonneg
  have hsumm : Summable fun x => (E x).toReal := Cslib.Probability.PMF.summable_toReal E
  have hle : ∑' x, (E x).toReal ≤ 1 := by
    rw [Cslib.Probability.PMF.tsum_toReal]
  have hlsc : IsLowerSemicomputable (fun x => (E x).toReal) :=
    isLowerSemicomputable_of_approx hf happrox
  obtain ⟨c1, hc1⟩ := exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    hnonneg hsumm hle hlsc
  obtain ⟨c2, hc2⟩ := exists_kPlain_le_universalPrefixBits_add
  refine ⟨c1 + c2, fun x hx => ?_⟩
  have hpos : 0 < (E x).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp hx) (PMF.apply_ne_top _ _)
  have hle_k := hc2 x
  have hne : kPlain x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_k
  have hnat : (kPlain x).toNat ≤ universalPrefixBits.complexity x + c2 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle_k
  have hreal : ((kPlain x).toNat : ℝ) ≤ (universalPrefixBits.complexity x : ℝ) + c2 := by
    exact_mod_cast hnat
  have hpref := hc1 x hpos
  push_cast
  linarith

/-! ### Section 2: Computable pair distribution Levin coding corollaries -/

private lemma telescoping_inv_prod (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 1) * (n + 2) : ℕ) : ℝ) =
      1 - 1 / ((N + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h1, h2]; ring

private lemma pairDist_snd_eq_sum {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) (n : ℕ) (y : List Bool) :
    (((D n).map Prod.snd) y).toReal =
      ((allBitsList n).map fun x' => (D n (x', y)).toReal).sum := by
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun xy => by
    by_cases h : y = xy.2 <;> simp [h, PMF.apply_ne_top])]
  let fin : Finset (List Bool × List Bool) := (allBitsList n).toFinset.image (fun x' => (x', y))
  rw [tsum_eq_sum (s := fin)]
  · rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    simp only [ite_true]
    rw [← List.sum_toFinset _ (nodup_allBitsList n)]
  · intro ⟨x', y'⟩ hnot
    by_cases hy' : y = y'
    · subst hy'
      have hx' : x' ∉ allBitsList n := fun h =>
        hnot (Finset.mem_image.mpr ⟨x', List.mem_toFinset.mpr h, rfl⟩)
      have hsupp : (x', y) ∉ (D n).support := fun h =>
        hx' (mem_allBitsList_iff.mpr (hD.support_len n (x', y) h).1)
      simp [(PMF.apply_eq_zero_iff (D n) (x', y)).mpr hsupp]
    · simp [hy']

private def condLevinUpper (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (n : ℕ) (x' y : List Bool) (m : ℕ) : ℕ × ℕ :=
  let v := f n x' y m
  (v.1 * (m + 1) + (v.2 + 1), (v.2 + 1) * (m + 1))

private def condLevinSumUpper (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (y : List Bool) (m : ℕ) : ℕ × ℕ :=
  (allBitsList y.length).foldl (fun acc x' => ratAdd acc (condLevinUpper f y.length x' y m))
    (0, 1)

private def condLevinGoodM (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (y : List Bool) (m : ℕ) : Bool :=
  let s := condLevinSumUpper f y m
  decide (0 < s.1 ∧ 4 * 2 ^ y.length * s.2 ≤ s.1 * (m + 1))

private def condLevinScanStep (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (y : List Bool) (m v powL : ℕ) (S : ℕ × ℕ)
    (st : Option (List Bool) × (ℕ × ℕ)) (x' : List Bool) :
    Option (List Bool) × (ℕ × ℕ) :=
  let next := ratAdd st.2 (condLevinUpper f y.length x' y m)
  st.1.casesOn
    (if v * next.2 * S.1 < next.1 * S.2 * powL then (some x', next) else (none, next))
    (fun found => (some found, next))

private def condLevinFindCode (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (y : List Bool) (m : ℕ) (q : List Bool) : Option (List Bool) :=
  ((allBitsList y.length).foldl
    (condLevinScanStep f y m (bitsVal q) (2 ^ q.length) (condLevinSumUpper f y m))
    (none, (0, 1))).1

private noncomputable def condLevinDec (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (encY : ℕ) (q : List Bool) : Part ℕ :=
  let y : List Bool := (Encodable.decode (α := List Bool) encY).getD []
  (Nat.rfind fun m => Part.some (condLevinGoodM f y m)).bind fun m =>
    Part.ofOption ((condLevinFindCode f y m q).map Encodable.encode)

private theorem condLevinUpper_pos (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (n : ℕ) (x' y : List Bool) (m : ℕ) :
    0 < (condLevinUpper f n x' y m).2 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

private theorem condLevinUpper_val (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (n : ℕ) (x' y : List Bool) (m : ℕ) :
    ((condLevinUpper f n x' y m).1 : ℝ) / ((condLevinUpper f n x' y m).2 : ℝ) =
      ratOfPair (f n x' y m) + 1 / ((m + 1 : ℕ) : ℝ) := by
  dsimp only [condLevinUpper]; rw [ratOfPair_eq]
  have h1 : (((f n x' y m).2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]

private theorem condLevin_fold_val (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (n : ℕ) (y : List Bool) (m : ℕ) (l : List (List Bool)) (acc : ℕ × ℕ) (hacc : 0 < acc.2) :
    0 < (l.foldl (fun a x' => ratAdd a (condLevinUpper f n x' y m)) acc).2 ∧
    (((l.foldl (fun a x' => ratAdd a (condLevinUpper f n x' y m)) acc).1 : ℝ) /
      ((l.foldl (fun a x' => ratAdd a (condLevinUpper f n x' y m)) acc).2 : ℝ) =
      (acc.1 : ℝ) / (acc.2 : ℝ) +
        (l.map fun x' => ratOfPair (f n x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum) := by
  induction l generalizing acc with
  | nil => simp [hacc]
  | cons x' rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hnext_pos : 0 < (ratAdd acc (condLevinUpper f n x' y m)).2 :=
      ratAdd_pos hacc (condLevinUpper_pos f n x' y m)
    obtain ⟨hpos, hval⟩ := ih (ratAdd acc (condLevinUpper f n x' y m)) hnext_pos
    refine ⟨hpos, ?_⟩
    rw [hval, ratAdd_val hacc (condLevinUpper_pos f n x' y m), condLevinUpper_val]
    ring

private theorem condLevin_sumUpper_spec (f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ)
    (y : List Bool) (m : ℕ) :
    0 < (condLevinSumUpper f y m).2 ∧
    ((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ) =
      ((allBitsList y.length).map fun x' =>
        ratOfPair (f y.length x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum := by
  obtain ⟨hpos, hval⟩ := condLevin_fold_val f y.length y m (allBitsList y.length) (0, 1) (by omega)
  simpa [condLevinSumUpper] using And.intro hpos hval

private theorem condLevin_exists_goodM {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) {f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ}
    (hf_approx : ∀ n x y m, |ratOfPair (f n x y m) - (D n (x, y)).toReal| ≤ 1 / ((m + 1 : ℕ) : ℝ))
    (y : List Bool) (hy_pos : 0 < (((D y.length).map Prod.snd) y).toReal) :
    ∃ m : ℕ, condLevinGoodM f y m = true := by
  let n := y.length
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (2 : ℝ) ^ n / (((D n).map Prod.snd) y).toReal)
  refine ⟨m, ?_⟩
  simp only [condLevinGoodM, decide_eq_true_eq]
  obtain ⟨hS_pos, hS_val⟩ := condLevin_sumUpper_spec f y m
  have hS_ge : (((D n).map Prod.snd) y).toReal ≤
      ((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ) := by
    rw [pairDist_snd_eq_sum hD n y, hS_val]
    refine List.sum_le_sum fun x' _ => ?_
    have := (abs_sub_le_iff.mp (hf_approx n x' y m)).2
    linarith
  have hS_pos_real : 0 < ((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ) :=
    lt_of_lt_of_le hy_pos hS_ge
  have hS1_pos : 0 < (condLevinSumUpper f y m).1 := by
    by_contra h0
    have h0' : (condLevinSumUpper f y m).1 = 0 := by omega
    rw [h0', Nat.cast_zero, zero_div] at hS_pos_real
    linarith
  refine ⟨hS1_pos, ?_⟩
  have hm_gt : 4 * (2 : ℝ) ^ n < (((D n).map Prod.snd) y).toReal * ((m + 1 : ℕ) : ℝ) := by
    have h1 : 4 * (2 : ℝ) ^ n < (((D n).map Prod.snd) y).toReal * (m : ℝ) := by
      have := (div_lt_iff₀ hy_pos).mp hm; linarith
    have h2 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hS2_pos : (0 : ℝ) < ((condLevinSumUpper f y m).2 : ℝ) := by exact_mod_cast hS_pos
  have hmul : 4 * (2 : ℝ) ^ n * ((condLevinSumUpper f y m).2 : ℝ) ≤
      ((condLevinSumUpper f y m).1 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have h1 : (((D n).map Prod.snd) y).toReal * ((condLevinSumUpper f y m).2 : ℝ) ≤
        ((condLevinSumUpper f y m).1 : ℝ) := (le_div_iff₀ hS2_pos).mp hS_ge
    nlinarith
  exact_mod_cast hmul

private theorem condLevin_goodM_le_two {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) {f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ}
    (hf_approx : ∀ n x y m, |ratOfPair (f n x y m) - (D n (x, y)).toReal| ≤ 1 / ((m + 1 : ℕ) : ℝ))
    (y : List Bool) (m : ℕ) (hgood : condLevinGoodM f y m = true) :
    ((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ) ≤
      2 * (((D y.length).map Prod.snd) y).toReal := by
  let n := y.length
  simp only [condLevinGoodM, decide_eq_true_eq] at hgood
  obtain ⟨hS_pos, hS_val⟩ := condLevin_sumUpper_spec f y m
  have hupper_sum : ((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ) ≤
      (((D n).map Prod.snd) y).toReal + 2 * (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) := by
    rw [hS_val, pairDist_snd_eq_sum hD n y]
    have h1 : ((allBitsList n).map fun x' =>
        ratOfPair (f n x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum ≤
        ((allBitsList n).map fun x' =>
          (D n (x', y)).toReal + 2 / ((m + 1 : ℕ) : ℝ)).sum := by
      refine List.sum_le_sum fun x' _ => ?_
      have hupper := (abs_sub_le_iff.mp (hf_approx n x' y m)).2
      have hlo_sub := (abs_sub_le_iff.mp (hf_approx n x' y m)).1
      have heq2 : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) =
          1 / ((m + 1 : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by ring
      linarith
    refine h1.trans (le_of_eq ?_)
    have hadd : ∀ l : List (List Bool),
        (l.map fun x' => (D n (x', y)).toReal + 2 / ((m + 1 : ℕ) : ℝ)).sum =
        (l.map fun x' => (D n (x', y)).toReal).sum +
          (l.length : ℝ) * (2 / ((m + 1 : ℕ) : ℝ)) := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
        push_cast; ring
    rw [hadd, length_allBitsList]
    push_cast; ring
  have herr : 2 * (2 : ℝ) ^ n / ((m + 1 : ℕ) : ℝ) ≤
      (((condLevinSumUpper f y m).1 : ℝ) / ((condLevinSumUpper f y m).2 : ℝ)) / 2 := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hS2_pos : (0 : ℝ) < ((condLevinSumUpper f y m).2 : ℝ) := by exact_mod_cast hS_pos
    have hcross : 4 * (2 : ℝ) ^ n * ((condLevinSumUpper f y m).2 : ℝ) ≤
        ((condLevinSumUpper f y m).1 : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hgood.2
    rw [div_le_iff₀ hm_pos, div_mul_eq_mul_div]
    refine le_div_iff₀ (by positivity : (0 : ℝ) < 2) |>.mpr ?_
    have h2 : 2 * (2 : ℝ) ^ n * 2 ≤
        ((condLevinSumUpper f y m).1 : ℝ) * ((m + 1 : ℕ) : ℝ) /
          ((condLevinSumUpper f y m).2 : ℝ) := by
      refine (le_div_iff₀ hS2_pos).mpr ?_
      linarith
    rwa [div_mul_eq_mul_div]
  linarith

private theorem condLevin_partrec {f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ}
    (hf_comp : Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
      f a.1.1.1 a.1.1.2 a.1.2 a.2)) :
    Partrec₂ (condLevinDec f) := by
  have hupper_comp : Computable (fun p : ((ℕ × List Bool) × List Bool) × ℕ =>
      condLevinUpper f p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    have hv1 := Computable.fst.comp hf_comp
    have hv2 := Computable.snd.comp hf_comp
    have hm1 : Computable (fun p : ((ℕ × List Bool) × List Bool) × ℕ => p.2 + 1) :=
      Primrec.succ.to_comp.comp Computable.snd
    have hv21 := Primrec.succ.to_comp.comp hv2
    exact (Computable.pair
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hv1 hm1) hv21)
      (Primrec.nat_mul.to_comp.comp hv21 hm1)).of_eq fun _ => rfl
  have hsumUpper_comp : Computable (fun p : List Bool × ℕ => condLevinSumUpper f p.1 p.2) := by
    have hlist : Computable (fun p : List Bool × ℕ => allBitsList p.1.length) :=
      primrec_allBitsList.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)
    have hstep : Computable₂ fun (p : List Bool × ℕ) (ax : (ℕ × ℕ) × List Bool) =>
        ratAdd ax.1 (condLevinUpper f p.1.length ax.2 p.1 p.2) := by
      have hy : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.1.1) :=
        Computable.fst.comp Computable.fst
      have hm : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.1.2) :=
        Computable.snd.comp Computable.fst
      have hacc : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.2.1) :=
        Computable.fst.comp Computable.snd
      have hx' : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.2.2) :=
        Computable.snd.comp Computable.snd
      have hn : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => q.1.1.length) :=
        Primrec.list_length.to_comp.comp hy
      have harg : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          (((q.1.1.length, q.2.2), q.1.1), q.1.2)) :=
        Computable.pair (Computable.pair (Computable.pair hn hx') hy) hm
      have hup : Computable (fun q : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          condLevinUpper f q.1.1.length q.2.2 q.1.1 q.1.2) :=
        (hupper_comp.comp harg).of_eq fun _ => rfl
      exact (computable_ratAdd.comp (Computable.pair hacc hup)).of_eq fun _ => rfl
    exact computable_list_foldl hlist (Computable.const (0, 1)) hstep
  have hgoodM_comp : Computable (fun p : List Bool × ℕ => condLevinGoodM f p.1 p.2) := by
    have hs1 := Computable.fst.comp hsumUpper_comp
    have hs2 := Computable.snd.comp hsumUpper_comp
    have hlen : Computable (fun p : List Bool × ℕ => p.1.length) :=
      Primrec.list_length.to_comp.comp Computable.fst
    have hlt2 : Computable₂ (fun u v : ℕ => decide (u < v)) :=
      (PrimrecPred.decide Primrec.nat_lt).to_comp
    have hle2 : Computable₂ (fun u v : ℕ => decide (u ≤ v)) :=
      (PrimrecPred.decide Primrec.nat_le).to_comp
    have hcond1 := hlt2.comp (Computable.const 0) hs1
    have hlhs := Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 4) (primrec_pow2.to_comp.comp hlen)) hs2
    have hrhs := Primrec.nat_mul.to_comp.comp hs1 (Primrec.succ.to_comp.comp Computable.snd)
    have hcond2 := hle2.comp hlhs hrhs
    have hand : Computable₂ and := Primrec.and.to_comp
    exact (hand.comp hcond1 hcond2).of_eq fun ⟨y, m⟩ => by simp [condLevinGoodM]
  have hfindCode_comp : Computable (fun p : (List Bool × ℕ) × List Bool =>
      condLevinFindCode f p.1.1 p.1.2 p.2) := by
    have hlist : Computable (fun p : (List Bool × ℕ) × List Bool => allBitsList p.1.1.length) :=
      primrec_allBitsList.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.fst))
    let stepFn : ((List Bool × ℕ) × List Bool) →
        ((Option (List Bool) × (ℕ × ℕ)) × List Bool) → Option (List Bool) × (ℕ × ℕ) :=
      fun p sx => condLevinScanStep f p.1.1 p.1.2 (bitsVal p.2) (2 ^ p.2.length)
        (condLevinSumUpper f p.1.1 p.1.2) sx.1 sx.2
    have hstep : Computable₂ stepFn := by
      have hy : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.1.1.1) := Computable.fst.comp (Computable.fst.comp Computable.fst)
      have hm : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.1.1.2) := Computable.snd.comp (Computable.fst.comp Computable.fst)
      have hq : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.1.2) := Computable.snd.comp Computable.fst
      have hst1 : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.2.1.1) := Computable.fst.comp (Computable.fst.comp Computable.snd)
      have hst2 : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.2.1.2) := Computable.snd.comp (Computable.fst.comp Computable.snd)
      have hx' : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.2.2) := Computable.snd.comp Computable.snd
      have hn : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          a.1.1.1.length) := Primrec.list_length.to_comp.comp hy
      have harg : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          (((a.1.1.1.length, a.2.2), a.1.1.1), a.1.1.2)) :=
        Computable.pair (Computable.pair (Computable.pair hn hx') hy) hm
      have hup : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2) :=
        (hupper_comp.comp harg).of_eq fun _ => rfl
      have hnext : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)) :=
        (computable_ratAdd.comp (Computable.pair hst2 hup)).of_eq fun _ => rfl
      have hS : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          condLevinSumUpper f a.1.1.1 a.1.1.2) :=
        (hsumUpper_comp.comp (Computable.pair hy hm)).of_eq fun _ => rfl
      have hv : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          bitsVal a.1.2) := (computable_bitsVal.comp hq).of_eq fun _ => rfl
      have hpowL : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          2 ^ a.1.2.length) :=
        (primrec_pow2.to_comp.comp (Primrec.list_length.to_comp.comp hq)).of_eq fun _ => rfl
      have hlhs : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          bitsVal a.1.2 *
            (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).2 *
            (condLevinSumUpper f a.1.1.1 a.1.1.2).1) :=
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp hv (Computable.snd.comp hnext))
          (Computable.fst.comp hS)).of_eq fun _ => rfl
      have hrhs : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).1 *
            (condLevinSumUpper f a.1.1.1 a.1.1.2).2 * 2 ^ a.1.2.length) :=
        (Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.fst.comp hnext) (Computable.snd.comp hS))
          hpowL).of_eq fun _ => rfl
      have hlt2 : Computable₂ (fun u v : ℕ => decide (u < v)) :=
        (PrimrecPred.decide Primrec.nat_lt).to_comp
      have hlt := hlt2.comp hlhs hrhs
      have hnoneBranch : Computable (fun a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool) =>
          if bitsVal a.1.2 *
              (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).2 *
              (condLevinSumUpper f a.1.1.1 a.1.1.2).1 <
            (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).1 *
              (condLevinSumUpper f a.1.1.1 a.1.1.2).2 * 2 ^ a.1.2.length then
            (some a.2.2, ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2))
          else (none, ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2))) :=
        (Computable.cond hlt
          (Computable.pair (Computable.option_some.comp hx') hnext)
          (Computable.pair (Computable.const none) hnext)).of_eq fun a => by
            by_cases h : bitsVal a.1.2 *
                (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).2 *
                (condLevinSumUpper f a.1.1.1 a.1.1.2).1 <
              (ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2)).1 *
                (condLevinSumUpper f a.1.1.1 a.1.1.2).2 * 2 ^ a.1.2.length <;> simp [h]
      have hsomeBranch : Computable₂ (fun (a :
          ((List Bool × ℕ) × List Bool) × ((Option (List Bool) × (ℕ × ℕ)) × List Bool))
          (found : List Bool) =>
          (some found, ratAdd a.2.1.2 (condLevinUpper f a.1.1.1.length a.2.2 a.1.1.1 a.1.1.2))) :=
        Computable.pair (Computable.option_some.comp Computable.snd)
          (hnext.comp Computable.fst)
      exact (Computable.option_casesOn hst1 hnoneBranch hsomeBranch).of_eq fun _ => rfl
    have hfold := computable_list_foldl hlist (Computable.const (none, (0, 1))) hstep
    exact (Computable.fst.comp hfold).of_eq fun _ => rfl
  have hy : Computable (fun p : ℕ × List Bool => (Encodable.decode (α := List Bool) p.1).getD []) :=
    Computable.option_getD (Computable.decode.comp Computable.fst) (Computable.const [])
  have hgoodArg : Computable (fun pm : (ℕ × List Bool) × ℕ =>
      ((Encodable.decode (α := List Bool) pm.1.1).getD [], pm.2)) :=
    Computable.pair (hy.comp Computable.fst) Computable.snd
  have hgoodP : Computable (fun pm : (ℕ × List Bool) × ℕ =>
      condLevinGoodM f ((Encodable.decode (α := List Bool) pm.1.1).getD []) pm.2) :=
    (hgoodM_comp.comp hgoodArg).of_eq fun _ => rfl
  have hfindM : Partrec (fun p : ℕ × List Bool =>
      Nat.rfind fun m =>
        Part.some (condLevinGoodM f ((Encodable.decode (α := List Bool) p.1).getD []) m)) :=
    Partrec.rfind hgoodP.partrec
  have hbody : Partrec₂ (fun (p : ℕ × List Bool) (m : ℕ) =>
      Part.ofOption ((condLevinFindCode f ((Encodable.decode (α := List Bool) p.1).getD [])
        m p.2).map Encodable.encode)) := by
    have harg : Computable (fun pm : (ℕ × List Bool) × ℕ =>
        (((Encodable.decode (α := List Bool) pm.1.1).getD [], pm.2), pm.1.2)) :=
      Computable.pair (Computable.pair (hy.comp Computable.fst) Computable.snd)
        (Computable.snd.comp Computable.fst)
    have hfc : Computable (fun pm : (ℕ × List Bool) × ℕ =>
        condLevinFindCode f ((Encodable.decode (α := List Bool) pm.1.1).getD []) pm.2 pm.1.2) :=
      (hfindCode_comp.comp harg).of_eq fun _ => rfl
    have hmap : Computable (fun pm : (ℕ × List Bool) × ℕ =>
        (condLevinFindCode f ((Encodable.decode (α := List Bool) pm.1.1).getD []) pm.2 pm.1.2).map
          Encodable.encode) :=
      (Computable.option_map hfc (Computable.encode.comp Computable.snd)).of_eq fun _ => rfl
    exact (Computable.ofOption hmap).of_eq fun _ => rfl
  exact (hfindM.bind hbody).of_eq fun _ => rfl

/-- **Conditional Levin coding for `ComputablePairDist`**:
for any computable pair distribution family `D` over `{0, 1}^n × {0, 1}^n`, there exists a constant
`c` such that for all `n` and all `(x, y) ∈ supp(D_n)`,
$$\mathsf{K}(x \mid y) \le -\log_2 D_n(x \mid y) + c.$$ -/
theorem levin_coding_computablePair_cond {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) :
    ∃ c : ℕ, ∀ (n : ℕ) (x y : List Bool), (x, y) ∈ (D n).support →
      ((condKPlain x y).toNat : ℝ) ≤ -Real.logb 2 (pairCondProb (D n) x y) + c := by
  obtain ⟨f, hf_comp, hf_approx⟩ := hD.exists_approx
  let upperPair := condLevinUpper f
  let sumUpper := condLevinSumUpper f
  let goodM := condLevinGoodM f
  let scanStep := condLevinScanStep f
  let findCode := condLevinFindCode f
  have hupper_pos := condLevinUpper_pos f
  have hupper_val := condLevinUpper_val f
  have hfold_val := condLevin_fold_val f
  have hsumUpper_spec := condLevin_sumUpper_spec f
  have hexists_goodM := condLevin_exists_goodM hD hf_approx
  have hS_le_two := condLevin_goodM_le_two hD hf_approx
  let dec := condLevinDec f
  have hdec_part : Partrec₂ dec := condLevin_partrec hf_comp
  obtain ⟨c0, hc0⟩ := DescriptionMethod.exists_ecomplexity_condUniversal_le_of_partrec₂ hdec_part
  refine ⟨c0 + 4, fun n x y hxy => ?_⟩
  have hxn : x.length = n := (hD.support_len n (x, y) hxy).1
  have hyn : y.length = n := (hD.support_len n (x, y) hxy).2
  have hxy_pos : 0 < (D n (x, y)).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp hxy) (PMF.apply_ne_top _ _)
  have hy_pos : 0 < (((D n).map Prod.snd) y).toReal := by
    have hle : (D n (x, y)) ≤ ((D n).map Prod.snd) y := by
      rw [PMF.map_apply]
      have h1 : D n (x, y) = @ite ℝ≥0∞ (y =
        (x, y).2) (Classical.propDecidable _) (D n (x, y)) 0 := by
        simp
      rw [h1]
      exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D n a) 0) (x, y)
    have hle_real : (D n (x, y)).toReal ≤ (((D n).map Prod.snd) y).toReal :=
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
    linarith
  have hy_pos' : 0 < (((D y.length).map Prod.snd) y).toReal := by simpa [hyn] using hy_pos
  obtain ⟨m₀, hm₀⟩ := hexists_goodM y hy_pos'
  have hdom : (Nat.rfind fun m => Part.some (goodM y m)).Dom :=
    Nat.rfind_dom.mpr ⟨m₀, Part.mem_some_iff.mpr hm₀.symm, fun _ => Part.some_dom _⟩
  obtain ⟨m, hm_mem⟩ : ∃ m : ℕ, m ∈ Nat.rfind fun m => Part.some (goodM y m) :=
    ⟨_, Part.get_mem hdom⟩
  have hm_good : goodM y m = true := by
    have := (Nat.mem_rfind.mp hm_mem).1
    exact (Part.mem_some_iff.mp this).symm
  have hpcond_pos : 0 < pairCondProb (D n) x y := div_pos hxy_pos hy_pos
  have hpcond_le1 : pairCondProb (D n) x y ≤ 1 := by
    rw [pairCondProb_eq]
    rw [div_le_one hy_pos]
    have hle : (D n (x, y)) ≤ ((D n).map Prod.snd) y := by
      rw [PMF.map_apply]
      have h1 : D n (x, y) = @ite ℝ≥0∞ (y =
        (x, y).2) (Classical.propDecidable _) (D n (x, y)) 0 := by
        simp
      rw [h1]
      exact le_tsum (fun a => @ite ℝ≥0∞ (y = a.2) (Classical.propDecidable _) (D n a) 0) (x, y)
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  let L : ℕ := ⌈-Real.logb 2 (pairCondProb (D n) x y)⌉₊ + 2
  have hx_mem : x ∈ allBitsList y.length := mem_allBitsList_iff.mpr (by omega)
  obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hx_mem
  let S := sumUpper y m
  obtain ⟨hS_pos, hS_val⟩ := hsumUpper_spec y m
  have hS1_pos : 0 < S.1 := by
    simp only [goodM, condLevinGoodM, decide_eq_true_eq] at hm_good; exact hm_good.1
  have hS_real_pos : (0 : ℝ) < (S.1 : ℝ) / (S.2 : ℝ) := by positivity
  let cumPref := pref.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) (0, 1)
  obtain ⟨hcP_pos, hcP_val⟩ := hfold_val y.length y m pref (0, 1) (by omega)
  let cumAfter := ratAdd cumPref (upperPair y.length x y m)
  have hcA_pos : 0 < cumAfter.2 := ratAdd_pos hcP_pos (hupper_pos y.length x y m)
  have hcA_val : (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) =
      (cumPref.1 : ℝ) / (cumPref.2 : ℝ) +
        (ratOfPair (f y.length x y m) + 1 / ((m + 1 : ℕ) : ℝ)) := by
    rw [ratAdd_val hcP_pos (hupper_pos y.length x y m), hupper_val]
  have hlo : (cumPref.1 : ℝ) / (cumPref.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) ≥ 0 := by positivity
  have hhi_le1 : (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) ≤ 1 := by
    rw [div_le_one hS_real_pos]
    have hsum_split : (S.1 : ℝ) / (S.2 : ℝ) =
        (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) +
          (suff.map fun x' => ratOfPair (f y.length x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum := by
      rw [hS_val, hsplit, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hcA_val, hcP_val]
      simp; ring
    have hsuff_nonneg : 0 ≤ (suff.map fun x' =>
        ratOfPair (f y.length x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum :=
      List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x', _, rfl⟩
        exact add_nonneg (ratOfPair_nonneg _) (by positivity)
    linarith
  have hwidth : 1 / ((2 : ℝ) ^ L) <
      (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) -
      (cumPref.1 : ℝ) / (cumPref.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) := by
    have hnum_ge : (D n (x, y)).toReal ≤
        ratOfPair (f y.length x y m) + 1 / ((m + 1 : ℕ) : ℝ) := by
      have := (abs_sub_le_iff.mp (hf_approx n x y m)).2
      rw [hyn]; linarith
    have hS_le := hS_le_two y m hm_good
    rw [hyn] at hS_le
    have hdiff : (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) -
        (cumPref.1 : ℝ) / (cumPref.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) =
        (ratOfPair (f y.length x y m) + 1 / ((m + 1 : ℕ) : ℝ)) / ((S.1 : ℝ) / (S.2 : ℝ)) := by
      rw [← sub_div, hcA_val]; ring
    rw [hdiff]
    have hge_half : pairCondProb (D n) x y / 2 ≤
        (ratOfPair (f y.length x y m) + 1 / ((m + 1 : ℕ) : ℝ)) / ((S.1 : ℝ) / (S.2 : ℝ)) := by
      rw [pairCondProb_eq]
      rw [div_div]
      calc (D n (x, y)).toReal / ((((D n).map Prod.snd) y).toReal * 2)
          ≤ (D n (x, y)).toReal / ((S.1 : ℝ) / (S.2 : ℝ)) :=
            div_le_div_of_nonneg_left hxy_pos.le hS_real_pos (by linarith)
        _ ≤ (ratOfPair (f y.length x y m) + 1 / ((m + 1 : ℕ) : ℝ)) / ((S.1 : ℝ) / (S.2 : ℝ)) :=
            div_le_div_of_nonneg_right hnum_ge hS_real_pos.le
    have h2L : 1 / ((2 : ℝ) ^ L) < pairCondProb (D n) x y / 2 := by
      have hceil : -Real.logb 2 (pairCondProb (D n) x y) ≤
          (⌈-Real.logb 2 (pairCondProb (D n) x y)⌉₊ : ℝ) := Nat.le_ceil _
      have hpow : (2 : ℝ) ^ (-(⌈-Real.logb 2 (pairCondProb (D n) x y)⌉₊ : ℝ)) ≤
          pairCondProb (D n) x y := by
        calc (2 : ℝ) ^ (-(⌈-Real.logb 2 (pairCondProb (D n) x y)⌉₊ : ℝ))
            ≤ (2 : ℝ) ^ (Real.logb 2 (pairCondProb (D n) x y)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = pairCondProb (D n) x y :=
              Real.rpow_logb (by norm_num) (by norm_num) hpcond_pos
      have h1 : 1 / ((2 : ℝ) ^ L) =
          (2 : ℝ) ^ (-(⌈-Real.logb 2 (pairCondProb (D n) x y)⌉₊ : ℝ)) / 4 := by
        dsimp only [L]
        rw [pow_add, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        ring
      rw [h1]
      linarith
    exact lt_of_lt_of_le h2L hge_half
  let loR : ℝ := (cumPref.1 : ℝ) / (cumPref.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ))
  let hiR : ℝ := (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ))
  let v : ℕ := ⌈loR * (2 : ℝ) ^ L⌉₊
  have hv_ge : loR ≤ (v : ℝ) / (2 : ℝ) ^ L := by
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hv_lt_hi : (v : ℝ) / (2 : ℝ) ^ L < hiR := by
    have hlt1 : (v : ℝ) < loR * (2 : ℝ) ^ L + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hlo (by positivity))
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (hiR - loR) * (2 : ℝ) ^ L := by
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)).mp hwidth
      dsimp only [hiR, loR]
      linarith
    linarith
  have hv_lt_pow : v < 2 ^ L := by
    have : (v : ℝ) < (2 : ℝ) ^ L := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)).mp
        (lt_of_lt_of_le hv_lt_hi hhi_le1)
      linarith
    exact_mod_cast this
  have hexists_q : ∃ q : List Bool, q.length = L ∧ bitsVal q = v := by
    have hbuild : ∀ (k u : ℕ), u < 2 ^ k → ∃ q : List Bool, q.length = k ∧ bitsVal q = u := by
      intro k
      induction k with
      | zero => intro u hu; refine ⟨[], rfl, by simp [bitsVal]; omega⟩
      | succ k ih =>
        intro u hu
        obtain ⟨q0, hq0_len, hq0_val⟩ := ih (u / 2) (by rw [pow_succ] at hu; omega)
        refine ⟨q0 ++ [decide (u % 2 = 1)], by simp [hq0_len], ?_⟩
        unfold bitsVal at hq0_val ⊢
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hq0_val]
        by_cases hmod : u % 2 = 1 <;> simp [hmod] <;> omega
    exact hbuild L v hv_lt_pow
  obtain ⟨q, hq_len, hq_val⟩ := hexists_q
  have hfind_eq : findCode y m q = some x := by
    change ((allBitsList y.length).foldl
      (scanStep y m (bitsVal q) (2 ^ q.length) S) (none, (0, 1))).1 = some x
    rw [hsplit, List.foldl_append]
    have hwalk : ∀ (l : List (List Bool)) (acc : ℕ × ℕ),
        0 < acc.2 →
        ((l.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) acc).1 : ℝ) /
          ((l.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) acc).2 : ℝ) /
          ((S.1 : ℝ) / (S.2 : ℝ)) ≤ (v : ℝ) / (2 : ℝ) ^ L →
        l.foldl (scanStep y m (bitsVal q) (2 ^ q.length) S) (none, acc) =
          (none, l.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) acc) := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons a rest ih =>
        intro acc hacc hle_end
        let next := ratAdd acc (upperPair y.length a y m)
        have hnext_pos : 0 < next.2 := ratAdd_pos hacc (hupper_pos y.length a y m)
        obtain ⟨_, hrest_val⟩ := hfold_val y.length y m rest next hnext_pos
        have hnext_le : (next.1 : ℝ) / (next.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) ≤
            (v : ℝ) / (2 : ℝ) ^ L := by
          have hnonneg : 0 ≤ (rest.map fun x' =>
              ratOfPair (f y.length x' y m) + 1 / ((m + 1 : ℕ) : ℝ)).sum :=
            List.sum_nonneg fun r hr => by
              rcases List.mem_map.mp hr with ⟨x', _, rfl⟩
              exact add_nonneg (ratOfPair_nonneg _) (by positivity)
          have hle1 : (next.1 : ℝ) / (next.2 : ℝ) ≤
              ((rest.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) next).1 : ℝ) /
              ((rest.foldl (fun a x' => ratAdd a (upperPair y.length x' y m)) next).2 : ℝ) := by
            rw [hrest_val]; linarith
          exact le_trans (div_le_div_of_nonneg_right hle1 hS_real_pos.le) hle_end
        have hnot_lt : ¬ (bitsVal q * next.2 * S.1 < next.1 * S.2 * 2 ^ q.length) := by
          rw [hq_val, hq_len]
          intro hlt
          have hreal : (v : ℝ) * (next.2 : ℝ) * (S.1 : ℝ) <
              (next.1 : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L := by exact_mod_cast hlt
          have hdiv : (v : ℝ) / (2 : ℝ) ^ L <
              (next.1 : ℝ) / (next.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) := by
            have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
            have hn2 : (0 : ℝ) < (next.2 : ℝ) := by exact_mod_cast hnext_pos
            have hS1' : (0 : ℝ) < (S.1 : ℝ) := by exact_mod_cast hS1_pos
            have hS2' : (0 : ℝ) < (S.2 : ℝ) := by exact_mod_cast hS_pos
            rw [div_div_div_eq, div_lt_div_iff₀ h2L (by positivity)]
            linarith
          linarith
        have hstep_a : scanStep y m (bitsVal q) (2 ^ q.length) S (none, acc) a = (none, next) := by
          dsimp only [scanStep, condLevinScanStep]
          exact ite_eq_right_iff.mpr fun h => absurd h hnot_lt
        rw [List.foldl_cons, hstep_a, List.foldl_cons]
        exact ih next hnext_pos (by simpa [List.foldl_cons] using hle_end)
    rw [hwalk pref (0, 1) (by omega) hv_ge, List.foldl_cons]
    have hlt_x : bitsVal q * cumAfter.2 * S.1 < cumAfter.1 * S.2 * 2 ^ q.length := by
      rw [hq_val, hq_len]
      have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hcA2 : (0 : ℝ) < (cumAfter.2 : ℝ) := by exact_mod_cast hcA_pos
      have hS1' : (0 : ℝ) < (S.1 : ℝ) := by exact_mod_cast hS1_pos
      have hS2' : (0 : ℝ) < (S.2 : ℝ) := by exact_mod_cast hS_pos
      have hdiv : (v : ℝ) / (2 : ℝ) ^ L <
          (cumAfter.1 : ℝ) / (cumAfter.2 : ℝ) / ((S.1 : ℝ) / (S.2 : ℝ)) := hv_lt_hi
      rw [div_div_div_eq, div_lt_div_iff₀ h2L (by positivity)] at hdiv
      have hmul' : (v : ℝ) * (cumAfter.2 : ℝ) * (S.1 : ℝ) <
          (cumAfter.1 : ℝ) * (S.2 : ℝ) * (2 : ℝ) ^ L := by linarith
      exact_mod_cast hmul'
    have hstep_x : scanStep y m (bitsVal q) (2 ^ q.length) S (none, cumPref) x =
        (some x, cumAfter) := by
      dsimp only [scanStep, condLevinScanStep]
      exact ite_eq_left_iff.mpr fun h => absurd hlt_x h
    have hstep_some : ∀ (acc : ℕ × ℕ) (a : List Bool),
        scanStep y m (bitsVal q) (2 ^ q.length) S (some x, acc) a =
          (some x, ratAdd acc (upperPair y.length a y m)) := fun _ _ => rfl
    rw [hstep_x]
    have hpres : ∀ (ls : List (List Bool)) (acc : ℕ × ℕ),
        (ls.foldl (scanStep y m (bitsVal q) (2 ^ q.length) S) (some x, acc)).1 = some x := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro acc
        rw [List.foldl_cons, hstep_some]
        exact ih _
    exact hpres suff cumAfter
  have hdec_mem : Encodable.encode x ∈ dec (Encodable.encode y) q := by
    have hdec_eq : dec (Encodable.encode y) q =
        (Nat.rfind fun m => Part.some (goodM y m)).bind
          (fun m => Part.ofOption ((findCode y m q).map Encodable.encode)) := by
      dsimp only [dec, condLevinDec]
      rw [Encodable.encodek, Option.getD_some]
    rw [hdec_eq, Part.mem_bind_iff]
    refine ⟨m, hm_mem, ?_⟩
    rw [hfind_eq]
    exact Part.mem_some (Encodable.encode x)
  have hK_le := hc0 (Encodable.encode y) q (Encodable.encode x) hdec_mem
  have hne : condKPlain x y ≠ ⊤ := condKPlain_ne_top x y
  have hnat : (condKPlain x y).toNat ≤ L + c0 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne, ← hq_len]
    exact hK_le
  have hneg_nonneg : 0 ≤ -Real.logb 2 (pairCondProb (D n) x y) := by
    have := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpcond_pos.le hpcond_le1
    linarith
  have hceil_lt := Nat.ceil_lt_add_one hneg_nonneg
  have hreal : ((condKPlain x y).toNat : ℝ) ≤ (L : ℝ) + c0 := by exact_mod_cast hnat
  dsimp only [L] at hreal
  push_cast at hreal ⊢
  linarith

/-- Joint Levin coding for `ComputablePairDist`:
`K(encPair(x, y)) ≤ -log₂ D_n(x, y) + 2 log₂(n + 2) + c`. -/
theorem levin_coding_computablePair_joint {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) :
    ∃ c : ℕ, ∀ (n : ℕ) (x y : List Bool), (x, y) ∈ (D n).support →
      ((kPlain (encPair encBits encBits (x, y))).toNat : ℝ) ≤
        -Real.logb 2 (D n (x, y)).toReal + 2 * Real.logb 2 (n + 2) + c := by
  obtain ⟨f, hf_comp, hf_approx⟩ := hD.exists_approx
  let μ : List Bool → ℝ := fun u =>
    let x := unframe u
    let y := dropFrame u
    if u = encPair encBits encBits (x, y) ∧ x.length = y.length then
      (D x.length (x, y)).toReal / (((x.length + 1) * (x.length + 2) : ℕ) : ℝ)
    else 0
  have hnonneg : ∀ u, 0 ≤ μ u := fun u => by dsimp only [μ]; split_ifs <;> positivity
  have hfin_le : ∀ F : Finset (List Bool), ∑ u ∈ F, μ u ≤ 1 := by
    intro F
    let N : ℕ := F.sup (fun u => (unframe u).length) + 1
    have hsplit : ∑ u ∈ F, μ u =
        ∑ n ∈ Finset.range N,
          ∑ u ∈ F.filter (fun u => (unframe u).length = n), μ u := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => (unframe u).length)
        (t := Finset.range N)]
      intro u hu
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun u => (unframe u).length) hu)
    rw [hsplit]
    have hper_n : ∀ n ∈ Finset.range N,
        ∑ u ∈ F.filter (fun u => (unframe u).length = n), μ u ≤
          1 / (((n + 1) * (n + 2) : ℕ) : ℝ) := by
      intro n _
      let G := F.filter (fun u => (unframe u).length = n ∧
        u = encPair encBits encBits (unframe u, dropFrame u) ∧
        (unframe u).length = (dropFrame u).length)
      have hsum_G : ∑ u ∈ F.filter (fun u => (unframe u).length = n), μ u =
          ∑ u ∈ G, (D n (unframe u, dropFrame u)).toReal /
            (((n + 1) * (n + 2) : ℕ) : ℝ) := by
        have hG_eq : (F.filter fun u => (unframe u).length = n).filter
            (fun u => u = encPair encBits encBits (unframe u, dropFrame u) ∧
              (unframe u).length = (dropFrame u).length) = G := by
          ext u
          simp only [G, Finset.mem_filter]
          tauto
        rw [← hG_eq, Finset.sum_filter (s := F.filter fun u => (unframe u).length = n)]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hlen := (Finset.mem_filter.mp hu).2
        dsimp only [μ]
        split_ifs with h
        · rw [hlen]
        · rfl
      rw [hsum_G, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hinj : Set.InjOn (fun u => (unframe u, dropFrame u)) (G : Set (List Bool)) := by
        intro u hu v hv heq
        have hu' := (Finset.mem_filter.mp hu).2.2.1
        have hv' := (Finset.mem_filter.mp hv).2.2.1
        calc u = encPair encBits encBits (unframe u, dropFrame u) := hu'
          _ = encPair encBits encBits (unframe v, dropFrame v) :=
            congrArg (encPair encBits encBits) heq
          _ = v := hv'.symm
      calc ∑ u ∈ G, (D n (unframe u, dropFrame u)).toReal
          = ∑ xy ∈ G.image (fun u => (unframe u, dropFrame u)), (D n xy).toReal :=
            (Finset.sum_image (f := fun xy => (D n xy).toReal)
              (g := fun u => (unframe u, dropFrame u))
              (fun a ha b hb heq => hinj ha hb heq)).symm
        _ ≤ ∑' xy, (D n xy).toReal :=
            (Cslib.Probability.PMF.summable_toReal (D n)).sum_le_tsum _
              (fun _ _ => ENNReal.toReal_nonneg)
        _ = 1 := Cslib.Probability.PMF.tsum_toReal (D n)
    calc ∑ n ∈ Finset.range N, ∑ u ∈ F.filter (fun u => (unframe u).length = n), μ u
        ≤ ∑ n ∈ Finset.range N, 1 / (((n + 1) * (n + 2) : ℕ) : ℝ) := Finset.sum_le_sum hper_n
      _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := telescoping_inv_prod N
      _ ≤ 1 := by
        have h0 : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
  have hsumm : Summable μ := summable_of_sum_le hnonneg hfin_le
  have hle1 : ∑' u, μ u ≤ 1 := hsumm.tsum_le_of_sum_le hfin_le
  let fμ : List Bool → ℕ → ℕ × ℕ := fun u m =>
    let x := unframe u
    let y := dropFrame u
    if u = encPair encBits encBits (x, y) ∧ x.length = y.length then
      let v := f x.length x y m
      let d := (x.length + 1) * (x.length + 2)
      (v.1, (v.2 + 1) * d - 1)
    else (0, 0)
  have hfμ_approx : ∀ u m, |ratOfPair (fμ u m) - μ u| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro u m
    dsimp only [fμ, μ]
    split_ifs with h
    · set x := unframe u
      set y := dropFrame u
      set v := f x.length x y m
      set d := (x.length + 1) * (x.length + 2)
      have hd1 : 1 ≤ d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hv2d : (v.2 + 1) * d - 1 + 1 = (v.2 + 1) * d := by
        have : 1 ≤ (v.2 + 1) * d := Nat.mul_pos (Nat.succ_pos _) hd1
        omega
      have hrat : ratOfPair (v.1, (v.2 + 1) * d - 1) = ratOfPair v / (d : ℝ) := by
        simp only [ratOfPair_eq]
        rw [hv2d, Nat.cast_mul, div_div]
      rw [hrat, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
      calc |ratOfPair v - (D x.length (x, y)).toReal| / (d : ℝ)
          ≤ (1 / ((m + 1 : ℕ) : ℝ)) / 1 := by
            refine div_le_div₀ (by positivity) (hf_approx x.length x y m) (by norm_num)
              (by exact_mod_cast hd1)
        _ = 1 / ((m + 1 : ℕ) : ℝ) := div_one _
    · simp only [ratOfPair_eq, Nat.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
  have hfμ_comp : Computable (fun a : List Bool × ℕ => fμ a.1 a.2) := by
    have hfr : Computable frame := ComputableInPolyTime.frame.isComputable.computable_bits
    have hunf : Computable unframe := ComputableInPolyTime.unframe.isComputable.computable_bits
    have hdrop : Computable dropFrame := ComputableInPolyTime.dropFrame.isComputable.computable_bits
    have hencP : Computable (fun xy : List Bool × List Bool => encPair encBits encBits xy) :=
      (Primrec.list_append.to_comp.comp (hfr.comp Computable.fst) Computable.snd).of_eq fun xy => by
        simp [encPair_apply]
    have hu := Computable.fst (α := List Bool) (β := ℕ)
    have hm := Computable.snd (α := List Bool) (β := ℕ)
    have hx := hunf.comp hu
    have hy := hdrop.comp hu
    have hxl := Primrec.list_length.to_comp.comp hx
    have hyl := Primrec.list_length.to_comp.comp hy
    have heqB : Computable₂ (fun u v : List Bool => decide (u = v)) :=
      (PrimrecPred.decide Primrec.eq).to_comp
    have heqN : Computable₂ (fun u v : ℕ => decide (u = v)) :=
      (PrimrecPred.decide Primrec.eq).to_comp
    have hcond1 := heqB.comp hu (hencP.comp (Computable.pair hx hy))
    have hcond2 := heqN.comp hxl hyl
    have hand : Computable₂ and := Primrec.and.to_comp
    have hcond := hand.comp hcond1 hcond2
    have harg : Computable (fun a : List Bool × ℕ =>
        ((((unframe a.1).length, unframe a.1), dropFrame a.1), a.2)) :=
      Computable.pair (Computable.pair (Computable.pair hxl hx) hy) hm
    have hv : Computable (fun a : List Bool × ℕ =>
        f (unframe a.1).length (unframe a.1) (dropFrame a.1) a.2) :=
      (hf_comp.comp harg).of_eq fun _ => rfl
    have hd : Computable (fun a : List Bool × ℕ =>
        ((unframe a.1).length + 1) * ((unframe a.1).length + 2)) :=
      (Primrec.nat_mul.to_comp.comp
        (Primrec.succ.to_comp.comp hxl)
        (Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp hxl))).of_eq fun _ => rfl
    have hthen : Computable (fun a : List Bool × ℕ =>
        let v := f (unframe a.1).length (unframe a.1) (dropFrame a.1) a.2
        let d := ((unframe a.1).length + 1) * ((unframe a.1).length + 2)
        (v.1, (v.2 + 1) * d - 1)) :=
      (Computable.pair (Computable.fst.comp hv)
        (Primrec.nat_sub.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp (Computable.snd.comp hv)) hd)
          (Computable.const 1))).of_eq fun _ => rfl
    exact (Computable.cond hcond hthen (Computable.const (0, 0))).of_eq fun ⟨u, m⟩ => by
      dsimp only [fμ]
      split_ifs with h
      · have ht : (decide (u = encPair encBits encBits (unframe u, dropFrame u)) &&
            decide ((unframe u).length = (dropFrame u).length)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact h
        change cond _ _ _ = _
        rw [ht]
        rfl
      · have hf : (decide (u = encPair encBits encBits (unframe u, dropFrame u)) &&
            decide ((unframe u).length = (dropFrame u).length)) = false := by
          rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          tauto
        change cond _ _ _ = _
        rw [hf]
        rfl
  have hlsc : IsLowerSemicomputable μ := isLowerSemicomputable_of_approx hfμ_comp hfμ_approx
  obtain ⟨c1, hc1⟩ := exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    hnonneg hsumm hle1 hlsc
  obtain ⟨c2, hc2⟩ := exists_kPlain_le_universalPrefixBits_add
  refine ⟨c1 + c2, fun n x y hxy => ?_⟩
  have hxn := (hD.support_len n (x, y) hxy).1
  have hyn := (hD.support_len n (x, y) hxy).2
  set u := encPair encBits encBits (x, y)
  have hu_unf : unframe u = x := unframe_encPair encBits encBits x y
  have hu_drop : dropFrame u = y := dropFrame_encPair encBits encBits x y
  have hμ_eq : μ u = (D n (x, y)).toReal / (((n + 1) * (n + 2) : ℕ) : ℝ) := by
    dsimp only [μ]; rw [hu_unf, hu_drop, hxn, hyn]; simp [u]
  have hD_pos : 0 < (D n (x, y)).toReal :=
    ENNReal.toReal_pos (Function.mem_support.mp hxy) (PMF.apply_ne_top _ _)
  have hμ_pos : 0 < μ u := by rw [hμ_eq]; positivity
  have hpref := hc1 u hμ_pos
  have hlog : -Real.logb 2 (μ u) ≤ -Real.logb 2 (D n (x, y)).toReal + 2 * Real.logb 2 (n + 2) := by
    rw [hμ_eq, Real.logb_div hD_pos.ne' (by positivity)]
    have h1 : (((n + 1) * (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have h2 : Real.logb 2 (((n + 1) * (n + 2) : ℕ) : ℝ) ≤
        Real.logb 2 (((n + 2 : ℕ) : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_pow] at h2
    push_cast at h2 ⊢
    linarith
  have hle_k := hc2 u
  have hne : kPlain u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_k
  have hnat : (kPlain u).toNat ≤ universalPrefixBits.complexity u + c2 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle_k
  have hreal : ((kPlain u).toNat : ℝ) ≤ (universalPrefixBits.complexity u : ℝ) + c2 := by
    exact_mod_cast hnat
  push_cast
  linarith

/-- Marginal Levin coding for `ComputablePairDist`:
`K(y) ≤ -log₂ D_n^{(2)}(y) + 2 log₂(n + 2) + c`. -/
theorem levin_coding_computablePair_snd {D : ℕ → PMF (List Bool × List Bool)}
    (hD : ComputablePairDist D) :
    ∃ c : ℕ, ∀ (n : ℕ) (y : List Bool), y.length = n →
      0 < (((D n).map Prod.snd) y).toReal →
      ((kPlain y).toNat : ℝ) ≤
        -Real.logb 2 (((D n).map Prod.snd) y).toReal + 2 * Real.logb 2 (n + 2) + c := by
  obtain ⟨f, hf_comp, hf_approx⟩ := hD.exists_approx
  let μ : List Bool → ℝ := fun y =>
    (((D y.length).map Prod.snd) y).toReal / (((y.length + 1) * (y.length + 2) : ℕ) : ℝ)
  have hnonneg : ∀ y, 0 ≤ μ y := fun y => by dsimp only [μ]; positivity
  have hfin_le : ∀ F : Finset (List Bool), ∑ y ∈ F, μ y ≤ 1 := by
    intro F
    let N : ℕ := F.sup List.length + 1
    have hsplit : ∑ y ∈ F, μ y =
        ∑ n ∈ Finset.range N, ∑ y ∈ F.filter (fun y => y.length = n), μ y := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := List.length) (t := Finset.range N)]
      intro y hy
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hy)
    rw [hsplit]
    have hper_n : ∀ n ∈ Finset.range N,
        ∑ y ∈ F.filter (fun y => y.length = n), μ y ≤
          1 / (((n + 1) * (n + 2) : ℕ) : ℝ) := by
      intro n _
      have hsum : ∑ y ∈ F.filter (fun y => y.length = n), μ y =
          (∑ y ∈ F.filter (fun y => y.length = n), (((D n).map Prod.snd) y).toReal) /
            (((n + 1) * (n + 2) : ℕ) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyn : y.length = n := (Finset.mem_filter.mp hy).2
        dsimp only [μ]; rw [hyn]
      rw [hsum]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc ∑ y ∈ F.filter (fun y => y.length = n), (((D n).map Prod.snd) y).toReal
          ≤ ∑' y, (((D n).map Prod.snd) y).toReal :=
            (Cslib.Probability.PMF.summable_toReal ((D n).map Prod.snd)).sum_le_tsum _
              (fun _ _ => ENNReal.toReal_nonneg)
        _ = 1 := Cslib.Probability.PMF.tsum_toReal _
    calc ∑ n ∈ Finset.range N, ∑ y ∈ F.filter (fun y => y.length = n), μ y
        ≤ ∑ n ∈ Finset.range N, 1 / (((n + 1) * (n + 2) : ℕ) : ℝ) := Finset.sum_le_sum hper_n
      _ = 1 - 1 / ((N + 1 : ℕ) : ℝ) := telescoping_inv_prod N
      _ ≤ 1 := by
        have h0 : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
        linarith
  have hsumm : Summable μ := summable_of_sum_le hnonneg hfin_le
  have hle1 : ∑' y, μ y ≤ 1 := hsumm.tsum_le_of_sum_le hfin_le
  let sumApprox : List Bool → ℕ → ℕ × ℕ := fun y m =>
    let n := y.length
    let m' := 2 ^ n * (m + 1)
    let raw := (allBitsList n).foldl (fun acc x' =>
      let v := f n x' y m'
      ratAdd acc (v.1, v.2 + 1)) (0, 1)
    let d := (n + 1) * (n + 2)
    (raw.1, raw.2 * d - 1)
  have hfoldl_spec : ∀ (y : List Bool) (m' : ℕ) (l : List (List Bool)) (acc : ℕ × ℕ),
      0 < acc.2 →
      0 < (l.foldl (fun a x' => let v := f y.length x' y m'; ratAdd a (v.1, v.2 + 1)) acc).2 ∧
      (((l.foldl (fun a x' => let v := f y.length x' y m'; ratAdd a (v.1, v.2 + 1)) acc).1 : ℝ) /
       ((l.foldl (fun a x' => let v := f y.length x' y m'; ratAdd a (v.1, v.2 + 1)) acc).2 : ℝ)) =
      (acc.1 : ℝ) / (acc.2 : ℝ) + (l.map fun x' => ratOfPair (f y.length x' y m')).sum := by
    intro y m' l
    induction l with
    | nil => intro acc hacc; simp [hacc]
    | cons x' tl ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hpos1 : 0 < (ratAdd acc ((f y.length x' y m').1, (f y.length x' y m').2 + 1)).2 :=
        ratAdd_pos hacc (Nat.succ_pos _)
      obtain ⟨hpos, hval⟩ := ih _ hpos1
      refine ⟨hpos, ?_⟩
      rw [hval, ratAdd_val hacc (Nat.succ_pos _)]
      rw [ratOfPair_eq]; push_cast; ring
  have happrox : ∀ y m, |ratOfPair (sumApprox y m) - μ y| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    intro y m
    let n := y.length
    let m' := 2 ^ n * (m + 1)
    let raw := (allBitsList n).foldl (fun acc x' =>
      let v := f n x' y m'; ratAdd acc (v.1, v.2 + 1)) (0, 1)
    let d := (n + 1) * (n + 2)
    obtain ⟨hraw_pos, hraw_val⟩ := hfoldl_spec y m' (allBitsList n) (0, 1) (by omega)
    have hraw_val' : (raw.1 : ℝ) / (raw.2 : ℝ) =
        ((allBitsList n).map fun x' => ratOfPair (f n x' y m')).sum := by
      simpa [raw, n, m'] using hraw_val
    have hd1 : 1 ≤ d := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hsub1 : raw.2 * d - 1 + 1 = raw.2 * d := by
      have : 1 ≤ raw.2 * d := Nat.mul_pos hraw_pos hd1
      omega
    have hrat : ratOfPair (sumApprox y m) = ((raw.1 : ℝ) / (raw.2 : ℝ)) / (d : ℝ) := by
      dsimp only [sumApprox]; rw [ratOfPair_eq]
      dsimp only [n, m', raw, d]
      rw [hsub1, Nat.cast_mul, div_div]
    rw [hrat]
    dsimp only [μ]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ))]
    have hdiff : |(raw.1 : ℝ) / (raw.2 : ℝ) - (((D n).map Prod.snd) y).toReal| ≤
        1 / ((m + 1 : ℕ) : ℝ) := by
      rw [hraw_val', pairDist_snd_eq_sum hD n y]
      have hlist_sub : ∀ l : List (List Bool),
          |(l.map fun x' => ratOfPair (f n x' y m')).sum -
            (l.map fun x' => (D n (x', y)).toReal).sum| ≤
          (l.length : ℝ) / ((m' + 1 : ℕ) : ℝ) := by
        intro l; induction l with
        | nil => simp
        | cons x' tl ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hf_approx n x' y m'
          have htri : |(ratOfPair (f n x' y m') + (tl.map fun x' => ratOfPair (f n x' y m')).sum) -
              ((D n (x', y)).toReal + (tl.map fun x' => (D n (x', y)).toReal).sum)| ≤
              |ratOfPair (f n x' y m') - (D n (x', y)).toReal| +
              |(tl.map fun x' => ratOfPair (f n x' y m')).sum -
                (tl.map fun x' => (D n (x', y)).toReal).sum| := by
            have heq : (ratOfPair (f n x' y m') + (tl.map fun x' => ratOfPair (f n x' y m')).sum) -
                ((D n (x', y)).toReal + (tl.map fun x' => (D n (x', y)).toReal).sum) =
                (ratOfPair (f n x' y m') - (D n (x', y)).toReal) +
                ((tl.map fun x' => ratOfPair (f n x' y m')).sum -
                  (tl.map fun x' => (D n (x', y)).toReal).sum) := by ring
            rw [heq]; exact abs_add_le _ _
          have hadd_div : 1 / ((m' + 1 : ℕ) : ℝ) + (tl.length : ℝ) / ((m' + 1 : ℕ) : ℝ) =
              ((tl.length : ℝ) + 1) / ((m' + 1 : ℕ) : ℝ) := by ring
          calc _ ≤ |ratOfPair (f n x' y m') - (D n (x', y)).toReal| +
                  |(tl.map fun x' => ratOfPair (f n x' y m')).sum -
                    (tl.map fun x' => (D n (x', y)).toReal).sum| := htri
            _ ≤ 1 / ((m' + 1 : ℕ) : ℝ) + (tl.length : ℝ) / ((m' + 1 : ℕ) : ℝ) :=
                add_le_add h1 ih
            _ = ((tl.length : ℝ) + 1) / ((m' + 1 : ℕ) : ℝ) := hadd_div
      refine (hlist_sub (allBitsList n)).trans ?_
      rw [length_allBitsList]
      have h1 : (2 : ℝ) ^ n * ((m + 1 : ℕ) : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by
        dsimp only [m']; push_cast; linarith
      refine (div_le_div_iff₀ (by positivity : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ))
        (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr ?_
      simpa [one_mul, Nat.cast_pow] using h1
    calc |(raw.1 : ℝ) / (raw.2 : ℝ) - (((D n).map Prod.snd) y).toReal| / (d : ℝ)
        ≤ (1 / ((m + 1 : ℕ) : ℝ)) / 1 :=
          div_le_div₀ (by positivity) hdiff (by norm_num) (by exact_mod_cast hd1)
      _ = 1 / ((m + 1 : ℕ) : ℝ) := div_one _
  have hsumApprox_comp : Computable (fun p : List Bool × ℕ => sumApprox p.1 p.2) := by
    have hlist : Computable (fun p : List Bool × ℕ => allBitsList p.1.length) :=
      primrec_allBitsList.to_comp.comp (Primrec.list_length.to_comp.comp Computable.fst)
    have hstep : Computable₂ fun (p : List Bool × ℕ) (ax : (ℕ × ℕ) × List Bool) =>
        let v := f p.1.length ax.2 p.1 (2 ^ p.1.length * (p.2 + 1))
        ratAdd ax.1 (v.1, v.2 + 1) := by
      have hy : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => a.1.1) :=
        Computable.fst.comp Computable.fst
      have hm : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => a.1.2) :=
        Computable.snd.comp Computable.fst
      have hacc : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => a.2.1) :=
        Computable.fst.comp Computable.snd
      have hx' : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => a.2.2) :=
        Computable.snd.comp Computable.snd
      have hn : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) => a.1.1.length) :=
        Primrec.list_length.to_comp.comp hy
      have hm' : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          2 ^ a.1.1.length * (a.1.2 + 1)) :=
        (Primrec.nat_mul.to_comp.comp (primrec_pow2.to_comp.comp hn)
          (Primrec.succ.to_comp.comp hm)).of_eq fun _ => rfl
      have harg : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          (((a.1.1.length, a.2.2), a.1.1), 2 ^ a.1.1.length * (a.1.2 + 1))) :=
        Computable.pair (Computable.pair (Computable.pair hn hx') hy) hm'
      have hv : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          f a.1.1.length a.2.2 a.1.1 (2 ^ a.1.1.length * (a.1.2 + 1))) :=
        (hf_comp.comp harg).of_eq fun _ => rfl
      have hvpair : Computable (fun a : (List Bool × ℕ) × ((ℕ × ℕ) × List Bool) =>
          let v := f a.1.1.length a.2.2 a.1.1 (2 ^ a.1.1.length * (a.1.2 + 1))
          (v.1, v.2 + 1)) :=
        (Computable.pair (Computable.fst.comp hv)
          (Primrec.succ.to_comp.comp (Computable.snd.comp hv))).of_eq fun _ => rfl
      exact (computable_ratAdd.comp (Computable.pair hacc hvpair)).of_eq fun _ => rfl
    have hraw := computable_list_foldl hlist (Computable.const (0, 1)) hstep
    have hn := Primrec.list_length.to_comp.comp (Computable.fst (α := List Bool) (β := ℕ))
    have hd := Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp hn)
      (Primrec.succ.to_comp.comp (Primrec.succ.to_comp.comp hn))
    exact (Computable.pair (Computable.fst.comp hraw)
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.snd.comp hraw) hd)
        (Computable.const 1))).of_eq fun _ => rfl
  have hlsc : IsLowerSemicomputable μ := isLowerSemicomputable_of_approx hsumApprox_comp happrox
  obtain ⟨c1, hc1⟩ := exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    hnonneg hsumm hle1 hlsc
  obtain ⟨c2, hc2⟩ := exists_kPlain_le_universalPrefixBits_add
  refine ⟨c1 + c2, fun n y hyn hy_pos => ?_⟩
  have hμ_eq : μ y = (((D n).map Prod.snd) y).toReal / (((n + 1) * (n + 2) : ℕ) : ℝ) := by
    dsimp only [μ]; rw [hyn]
  have hμ_pos : 0 < μ y := by rw [hμ_eq]; positivity
  have hpref := hc1 y hμ_pos
  have hlog : -Real.logb 2 (μ y) ≤
      -Real.logb 2 (((D n).map Prod.snd) y).toReal + 2 * Real.logb 2 (n + 2) := by
    rw [hμ_eq, Real.logb_div hy_pos.ne' (by positivity)]
    have h1 : (((n + 1) * (n + 2) : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have h2 : Real.logb 2 (((n + 1) * (n + 2) : ℕ) : ℝ) ≤
        Real.logb 2 (((n + 2 : ℕ) : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
    rw [Real.logb_pow] at h2
    push_cast at h2 ⊢
    linarith
  have hle_k := hc2 y
  have hne : kPlain y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_k
  have hnat : (kPlain y).toNat ≤ universalPrefixBits.complexity y + c2 := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hle_k
  have hreal : ((kPlain y).toNat : ℝ) ≤ (universalPrefixBits.complexity y : ℝ) + c2 := by
    exact_mod_cast hnat
  push_cast
  linarith

end Papers.arxiv_2409_12744
