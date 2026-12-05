module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasief Khlaif, Mohammad Saleh, "Further
   Notes on Tightness", arXiv:2411.12410, https://arxiv.org/abs/2411.12410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.CEPRing
public import Mathlib.Data.DFinsupp.Module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_12410.Counterexamples
public import Papers.arxiv_2411_12410.Preliminaries

import Mathlib.Algebra.Field.Opposite
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Injective.Basic

/-!
# Minimal Counterexamples and Universal Impossibility Results

Constructs the module-theoretic counterexamples and universal impossibility theorems refuting
inaccurate claims in Sections 4.1 and 4.2 of Nasief Khlaif and Mohammad Saleh, *Further Notes on
Tightness* (`arXiv:2411.12410`), verified unconditionally under standard Lean axioms.

## Main declarations

* `counterexample_rem_4_6_left`, `counterexample_rem_4_6_right`: finitely generated tight and
  quasi tight modules over `TrivSqZeroExt A A` (`A = (Module.End ℚ (ℕ →₀ ℚ))ᵐᵒᵖ`) and its
  opposite ring that are not weakly injective (Remark 4.6).
* `counterexample_cor_4_19_literal`, `counterexample_cor_4_19_literal_right`: `ℚ` and `ℚᵐᵒᵖ`
  are injective and weakly injective yet not literally minimally tight.
* `counterexample_cor_4_19_and_thm_4_25_nonzero`,
  `counterexample_cor_4_19_and_thm_4_25_nonzero_right`: over `ℚ` and `ℚᵐᵒᵖ`, `ℚ × ℚ` and
  `ℚᵐᵒᵖ × ℚᵐᵒᵖ` fail nonzero-minimal tightness (Corollary 4.19, Theorem 4.25(5)).
* `counterexample_thm_4_22_literal_zmod_four`, `counterexample_thm_4_22_literal_zmod_four_right`:
  `ZMod 4` is Artinian CEP whose regular module fails literal minimal self-tightness.
* `not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial`,
  `not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial`, and `*_right`: universal
  refutation of Theorem 4.23 and Theorem 4.24(15–18) over every nontrivial ring.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  Section 4.1 Remark 4.6; Section 4.2 Corollary 4.19, Theorems 4.22–4.25(5).

## Formalization Notes

* Proves genuine counterexamples for Remark 4.6, Corollary 4.19, literal Theorem 4.22,
  Theorem 4.23, Theorem 4.24(15–18), and Theorem 4.25(5) under the paper's assumptions.
-/

public section

namespace Papers.arxiv_2411_12410

universe u

/-! ### Counterexample 3: Finitely Generated Tight / Quasi Tight Module Not Weakly Injective -/

private abbrev RatSeq := ℕ →₀ ℚ
private abbrev EndOpRat := (Module.End ℚ RatSeq)ᵐᵒᵖ
private abbrev TszeEndOpRat := TrivSqZeroExt EndOpRat EndOpRat

private noncomputable def splitEvenIncl : RatSeq →ₗ[ℚ] RatSeq :=
  Finsupp.lsum ℚ fun n : ℕ ↦ Finsupp.lsingle (2 * n)

private noncomputable def splitOddIncl : RatSeq →ₗ[ℚ] RatSeq :=
  Finsupp.lsum ℚ fun n : ℕ ↦ Finsupp.lsingle (2 * n + 1)

private noncomputable def splitEvenProj : RatSeq →ₗ[ℚ] RatSeq :=
  Finsupp.lsum ℚ fun m : ℕ ↦ if m % 2 = 0 then Finsupp.lsingle (m / 2) else 0

private noncomputable def splitOddProj : RatSeq →ₗ[ℚ] RatSeq :=
  Finsupp.lsum ℚ fun m : ℕ ↦ if m % 2 = 1 then Finsupp.lsingle (m / 2) else 0

private lemma splitEvenProj_comp_incl : splitEvenProj ∘ₗ splitEvenIncl = LinearMap.id := by
  apply Finsupp.lhom_ext; intro k r; simp [splitEvenIncl, splitEvenProj]

private lemma splitOddProj_comp_incl : splitOddProj ∘ₗ splitOddIncl = LinearMap.id := by
  apply Finsupp.lhom_ext; intro k r
  simp [splitOddIncl, splitOddProj, show (2 * k + 1) / 2 = k by omega]

private lemma splitOddProj_comp_evenIncl : splitOddProj ∘ₗ splitEvenIncl = 0 := by
  apply Finsupp.lhom_ext; intro k r; simp [splitEvenIncl, splitOddProj]

private lemma splitEvenProj_comp_oddIncl : splitEvenProj ∘ₗ splitOddIncl = 0 := by
  apply Finsupp.lhom_ext; intro k r; simp [splitOddIncl, splitEvenProj]

private lemma splitIncl_proj_sum :
    splitEvenIncl ∘ₗ splitEvenProj + splitOddIncl ∘ₗ splitOddProj = LinearMap.id := by
  apply Finsupp.lhom_ext; intro m r
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    splitEvenProj, splitOddProj, Finsupp.lsum_single]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · simp [hm, splitEvenIncl, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
  · simp [hm, splitOddIncl, show 2 * (m / 2) + 1 = m by omega]

private lemma baer_endOpRat : Module.Baer EndOpRat EndOpRat := by
  intro I φ
  let J : Submodule ℚ (Module.End ℚ RatSeq) :=
    { carrier := {f | MulOpposite.op f ∈ I}
      zero_mem' := I.zero_mem
      add_mem' := fun hf hg ↦ I.add_mem hf hg
      smul_mem' := fun q f hf ↦ by
        have hcomp : q • f = f ∘ₗ (q • LinearMap.id) := LinearMap.ext fun _ ↦ by simp
        change MulOpposite.op (q • f) ∈ I; rw [hcomp]
        exact I.mul_mem_left (MulOpposite.op (q • LinearMap.id)) hf }
  let e0 : RatSeq := Finsupp.single 0 1
  let ev0 : J →ₗ[ℚ] RatSeq :=
    { toFun := fun j ↦ j.1 e0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let evPhi : J →ₗ[ℚ] RatSeq :=
    { toFun := fun j ↦ MulOpposite.unop (φ ⟨MulOpposite.op j.1, j.2⟩) e0
      map_add' := fun j₁ j₂ ↦ by
        have hmem : (⟨MulOpposite.op (j₁ + j₂).1, (j₁ + j₂).2⟩ : I) =
            ⟨MulOpposite.op j₁.1, j₁.2⟩ + ⟨MulOpposite.op j₂.1, j₂.2⟩ := rfl
        rw [hmem, map_add, MulOpposite.unop_add, LinearMap.add_apply]
      map_smul' := fun q j ↦ by
        let sq : Module.End ℚ RatSeq := q • LinearMap.id
        have hsmul : q • j.1 = j.1 ∘ₗ sq := LinearMap.ext fun _ ↦ by simp [sq]
        have hmem : (⟨MulOpposite.op (q • j).1, (q • j).2⟩ : I) =
            (MulOpposite.op sq : EndOpRat) • ⟨MulOpposite.op j.1, j.2⟩ :=
          Subtype.ext (by change MulOpposite.op (q • j.1) = MulOpposite.op sq * _; rw [hsmul]; rfl)
        rw [hmem, φ.map_smul]
        change MulOpposite.unop (MulOpposite.op sq * φ ⟨MulOpposite.op j.1, j.2⟩) e0 = _
        rw [MulOpposite.unop_mul, MulOpposite.unop_op]; exact LinearMap.map_smul _ q e0 }
  let pCoord0 : Module.End ℚ RatSeq := Finsupp.lsingle 0 ∘ₗ Finsupp.lapply 0
  have hpCoord0_e0 : pCoord0 e0 = e0 := by simp [pCoord0, e0]
  have hker : LinearMap.ker ev0 ≤ LinearMap.ker evPhi := by
    intro j hj; rw [LinearMap.mem_ker] at hj ⊢
    have hj_comp : j.1 ∘ₗ pCoord0 = 0 := by
      apply Finsupp.lhom_ext; intro n r; rw [LinearMap.comp_apply, LinearMap.zero_apply]
      by_cases hn : n = 0
      · subst hn
        rw [show pCoord0 (Finsupp.single 0 r) = r • e0 by simp [pCoord0, e0, Finsupp.smul_single],
          map_smul]
        exact smul_eq_zero.mpr (Or.inr hj)
      · rw [show pCoord0 (Finsupp.single n r) = 0 by
          simp [pCoord0, Finsupp.single_eq_of_ne (Ne.symm hn)], map_zero]
    have hzero : φ ((MulOpposite.op pCoord0 : EndOpRat) • ⟨MulOpposite.op j.1, j.2⟩) = 0 := by
      rw [show (MulOpposite.op pCoord0 : EndOpRat) • ⟨MulOpposite.op j.1, j.2⟩ = (0 : I) from
        Subtype.ext (congrArg MulOpposite.op hj_comp), map_zero]
    rw [φ.map_smul] at hzero
    have h0 := congrArg (fun f : Module.End ℚ RatSeq ↦ f e0) (congrArg MulOpposite.unop hzero)
    change (MulOpposite.unop (φ ⟨MulOpposite.op j.1, j.2⟩)) (pCoord0 e0) = 0 at h0
    rwa [hpCoord0_e0] at h0
  let ψ0 : LinearMap.range ev0 →ₗ[ℚ] RatSeq :=
    (Submodule.liftQ (LinearMap.ker ev0) evPhi hker) ∘ₗ
      (LinearMap.quotKerEquivRange ev0).symm.toLinearMap
  obtain ⟨H, hH⟩ := LinearMap.exists_extend ψ0
  have hH_apply : ∀ j : J, H (j.1 e0) = MulOpposite.unop (φ ⟨MulOpposite.op j.1, j.2⟩) e0 :=
    fun j ↦ by
      have heq : (LinearMap.quotKerEquivRange ev0).symm ⟨ev0 j, j, rfl⟩ =
          (LinearMap.ker ev0).mkQ j := by
        apply (LinearMap.quotKerEquivRange ev0).injective
        rw [(LinearMap.quotKerEquivRange ev0).apply_symm_apply]; rfl
      have h1 : H (ev0 j) = ψ0 ⟨ev0 j, j, rfl⟩ := LinearMap.congr_fun hH ⟨ev0 j, j, rfl⟩
      change H (ev0 j) = evPhi j; rw [h1]
      change (Submodule.liftQ (LinearMap.ker ev0) evPhi hker)
        ((LinearMap.quotKerEquivRange ev0).symm ⟨ev0 j, j, rfl⟩) = evPhi j
      rw [heq]; rfl
  refine ⟨LinearMap.mulRight EndOpRat (MulOpposite.op H), fun x hx ↦ ?_⟩
  rcases MulOpposite.op_surjective x with ⟨f, rfl⟩
  apply MulOpposite.unop_injective; refine LinearMap.ext fun v ↦ ?_
  let cv : Module.End ℚ RatSeq := LinearMap.toSpanSingleton ℚ RatSeq v ∘ₗ Finsupp.lapply 0
  have hcv_e0 : cv e0 = v := by simp [cv, e0]
  have h1 := hH_apply ⟨f ∘ₗ cv, I.mul_mem_left (MulOpposite.op cv) hx⟩
  change H (f (cv e0)) =
    MulOpposite.unop (φ ((MulOpposite.op cv : EndOpRat) • ⟨MulOpposite.op f, hx⟩)) e0 at h1
  rw [hcv_e0, φ.map_smul] at h1
  change H (f v) = (MulOpposite.unop (φ ⟨MulOpposite.op f, hx⟩)) (cv e0) at h1
  rw [hcv_e0] at h1
  change (MulOpposite.unop (MulOpposite.op f * MulOpposite.op H)) v = _
  rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op]; exact h1

private lemma tsze_inl_mul_add_inr {A : Type u} [Ring A] (r a b : A) :
    (TrivSqZeroExt.inl r : TrivSqZeroExt A A) * (TrivSqZeroExt.inl a + TrivSqZeroExt.inr b) =
      TrivSqZeroExt.inl (r * a) + TrivSqZeroExt.inr (r * b) := by
  ext <;> simp

private lemma tsze_add_pair {A : Type u} [AddCommGroup A] (a₁ b₁ a₂ b₂ : A) :
    (TrivSqZeroExt.inl a₁ + TrivSqZeroExt.inr b₁ : TrivSqZeroExt A A) +
      (TrivSqZeroExt.inl a₂ + TrivSqZeroExt.inr b₂) =
      TrivSqZeroExt.inl (a₁ + a₂) + TrivSqZeroExt.inr (b₁ + b₂) := by
  rw [TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]; abel

private lemma baer_tsze_self {A : Type u} [Ring A] (hA : Module.Baer A A) :
    Module.Baer (TrivSqZeroExt A A) (TrivSqZeroExt A A) := by
  intro L φ
  let L0 : Ideal A :=
    { carrier := {x | TrivSqZeroExt.inr x ∈ L}
      zero_mem' := by simp [L.zero_mem]
      add_mem' := fun hx hy ↦ by
        change TrivSqZeroExt.inr (_ + _) ∈ L; rw [TrivSqZeroExt.inr_add]; exact L.add_mem hx hy
      smul_mem' := fun a x hx ↦ by
        change TrivSqZeroExt.inr (a • x) ∈ L; rw [← TrivSqZeroExt.inl_mul_inr]
        exact L.mul_mem_left (TrivSqZeroExt.inl a) hx }
  have hφ_inr_fst : ∀ (x : A) (hx : x ∈ L0), (φ ⟨TrivSqZeroExt.inr x, hx⟩).fst = 0 := fun x hx ↦ by
    have hsmul : (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) •
        (⟨TrivSqZeroExt.inr x, hx⟩ : L) = 0 := Subtype.ext (TrivSqZeroExt.inr_mul_inr A 1 x)
    have h0 : (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) *
        φ ⟨TrivSqZeroExt.inr x, hx⟩ = 0 := by
      change (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) • φ ⟨TrivSqZeroExt.inr x, hx⟩ = 0
      rw [← φ.map_smul, hsmul, map_zero]
    simpa [TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd h0
  let γ : L0 →ₗ[A] A :=
    { toFun := fun x ↦ (φ ⟨TrivSqZeroExt.inr x.1, x.2⟩).snd
      map_add' := fun x y ↦ by
        have hxy : (⟨TrivSqZeroExt.inr (x + y).1, (x + y).2⟩ : L) =
            ⟨TrivSqZeroExt.inr x.1, x.2⟩ + ⟨TrivSqZeroExt.inr y.1, y.2⟩ := by ext <;> simp
        rw [hxy, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun a x ↦ by
        have hax : (⟨TrivSqZeroExt.inr (a • x).1, (a • x).2⟩ : L) =
            (TrivSqZeroExt.inl a : TrivSqZeroExt A A) • ⟨TrivSqZeroExt.inr x.1, x.2⟩ :=
          Subtype.ext (TrivSqZeroExt.inl_mul_inr a x.1).symm
        rw [hax, φ.map_smul]
        change (TrivSqZeroExt.inl a * φ ⟨TrivSqZeroExt.inr x.1, x.2⟩).snd = _
        simp [TrivSqZeroExt.snd_mul] }
  obtain ⟨γ', hγ'⟩ := hA L0 γ
  let h1 : A := γ' 1
  have hγ_mul : ∀ (x : A) (hx : x ∈ L0), (φ ⟨TrivSqZeroExt.inr x, hx⟩).snd = x * h1 := fun x hx ↦
    (hγ' x hx).symm.trans (by simpa [h1] using γ'.map_smul x 1)
  let φ' : L →ₗ[TrivSqZeroExt A A] TrivSqZeroExt A A :=
    φ - (LinearMap.mulRight (TrivSqZeroExt A A) (TrivSqZeroExt.inl h1) ∘ₗ L.subtype)
  have hφ'_inr : ∀ (x : A) (hx : x ∈ L0), φ' ⟨TrivSqZeroExt.inr x, hx⟩ = 0 := fun x hx ↦ by
    ext
    · simp [φ', hφ_inr_fst x hx]
    · simp [φ', hγ_mul x hx, TrivSqZeroExt.inr_mul_inl]
  have hφ'_fst : ∀ z : L, (φ' z).fst = 0 := fun z ↦ by
    have hmem : TrivSqZeroExt.inr z.1.fst ∈ L := by
      have hmul : (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) * z.1 =
          TrivSqZeroExt.inr z.1.fst := by ext <;> simp [TrivSqZeroExt.snd_mul]
      rw [← hmul]; exact L.mul_mem_left (TrivSqZeroExt.inr 1) z.2
    have hsmul : (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) • z =
        ⟨TrivSqZeroExt.inr z.1.fst, hmem⟩ :=
      Subtype.ext (by ext <;> simp [TrivSqZeroExt.snd_mul])
    have h0 : (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) * φ' z = 0 := by
      change (TrivSqZeroExt.inr (1 : A) : TrivSqZeroExt A A) • φ' z = 0
      rw [← φ'.map_smul, hsmul, hφ'_inr z.1.fst hmem]
    simpa [TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd h0
  have hφ'_eq : ∀ z w : L, z.1.fst = w.1.fst → φ' z = φ' w := fun z w hzw ↦ by
    have hmem : z.1.snd - w.1.snd ∈ L0 := by
      change TrivSqZeroExt.inr (z.1.snd - w.1.snd) ∈ L
      rw [show TrivSqZeroExt.inr (z.1.snd - w.1.snd) = z.1 - w.1 by ext <;> simp [hzw]]
      exact L.sub_mem z.2 w.2
    rw [← sub_eq_zero, ← map_sub,
      show z - w = ⟨TrivSqZeroExt.inr (z.1.snd - w.1.snd), hmem⟩ from
        Subtype.ext (by ext <;> simp [hzw])]
    exact hφ'_inr _ hmem
  let L1 : Ideal A :=
    { carrier := {a | ∃ b : A, TrivSqZeroExt.inl a + TrivSqZeroExt.inr b ∈ L}
      zero_mem' := ⟨0, by simp [L.zero_mem]⟩
      add_mem' := fun ⟨b1, hb1⟩ ⟨b2, hb2⟩ ↦ ⟨b1 + b2, by
        rw [← tsze_add_pair]; exact L.add_mem hb1 hb2⟩
      smul_mem' := fun r a ⟨b, hb⟩ ↦ ⟨r * b, by
        change TrivSqZeroExt.inl (r * a) + TrivSqZeroExt.inr (r * b) ∈ L
        rw [← tsze_inl_mul_add_inr]; exact L.mul_mem_left (TrivSqZeroExt.inl r) hb⟩ }
  let δ : L1 →ₗ[A] A :=
    { toFun := fun a ↦
        (φ' ⟨TrivSqZeroExt.inl a.1 + TrivSqZeroExt.inr a.2.choose, a.2.choose_spec⟩).snd
      map_add' := fun a b ↦ by
        have hab : TrivSqZeroExt.inl (a.1 + b.1) + TrivSqZeroExt.inr (a.2.choose + b.2.choose) ∈
            L := by rw [← tsze_add_pair]; exact L.add_mem a.2.choose_spec b.2.choose_spec
        have hweq := hφ'_eq ⟨TrivSqZeroExt.inl (a + b).1 + TrivSqZeroExt.inr (a + b).2.choose,
          (a + b).2.choose_spec⟩ ⟨_, hab⟩ rfl
        have hsum : (⟨_, hab⟩ : L) = ⟨_, a.2.choose_spec⟩ + ⟨_, b.2.choose_spec⟩ :=
          Subtype.ext (tsze_add_pair _ _ _ _).symm
        rw [hweq, hsum, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r a ↦ by
        have hra : TrivSqZeroExt.inl (r * a.1) + TrivSqZeroExt.inr (r * a.2.choose) ∈ L := by
          rw [← tsze_inl_mul_add_inr]; exact L.mul_mem_left (TrivSqZeroExt.inl r) a.2.choose_spec
        have hweq := hφ'_eq ⟨TrivSqZeroExt.inl (r • a).1 + TrivSqZeroExt.inr (r • a).2.choose,
          (r • a).2.choose_spec⟩ ⟨_, hra⟩ rfl
        have hsm : (⟨_, hra⟩ : L) =
            (TrivSqZeroExt.inl r : TrivSqZeroExt A A) • ⟨_, a.2.choose_spec⟩ :=
          Subtype.ext (tsze_inl_mul_add_inr r a.1 a.2.choose).symm
        rw [hweq, hsm, φ'.map_smul]
        change ((TrivSqZeroExt.inl r : TrivSqZeroExt A A) * _).snd = r * _
        simp [TrivSqZeroExt.snd_mul] }
  obtain ⟨δ', hδ'⟩ := hA L1 δ
  let h2 : A := δ' 1
  refine ⟨LinearMap.mulRight _ (TrivSqZeroExt.inl h1 + TrivSqZeroExt.inr h2), fun z hzL ↦ ?_⟩
  let hz1 : z.fst ∈ L1 := ⟨z.snd, by simpa [TrivSqZeroExt.inl_fst_add_inr_snd_eq] using hzL⟩
  have hδ_eq : (φ' ⟨z, hzL⟩).snd = z.fst * h2 := by
    rw [hφ'_eq ⟨z, hzL⟩ ⟨_, hz1.choose_spec⟩ (by simp)]
    change δ ⟨z.fst, hz1⟩ = z.fst * h2
    rw [← hδ' z.fst hz1]; simpa [h2] using δ'.map_smul z.fst 1
  have hφ'z : φ' ⟨z, hzL⟩ = z * TrivSqZeroExt.inr h2 := by
    ext <;> simp [hφ'_fst ⟨z, hzL⟩, hδ_eq, TrivSqZeroExt.snd_mul]
  have hsum : φ ⟨z, hzL⟩ = φ' ⟨z, hzL⟩ + z * TrivSqZeroExt.inl h1 := by simp [φ']
  rw [hsum, hφ'z, ← mul_add, add_comm, LinearMap.mulRight_apply]

private lemma baer_of_ringEquiv {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S)
    (hR : Module.Baer R R) : Module.Baer S S := by
  intro J φ
  let I : Ideal R :=
    { carrier := {r | e r ∈ J}
      zero_mem' := by simp [J.zero_mem]
      add_mem' := fun ha hb ↦ by simpa using J.add_mem ha hb
      smul_mem' := fun a r hr ↦ by simpa using J.mul_mem_left (e a) hr }
  let ψ : I →ₗ[R] R :=
    { toFun := fun r ↦ e.symm (φ ⟨e r.1, r.2⟩)
      map_add' := fun r₁ r₂ ↦ by
        rw [show (⟨e (r₁ + r₂).1, (r₁ + r₂).2⟩ : J) = ⟨e r₁.1, r₁.2⟩ + ⟨e r₂.1, r₂.2⟩ from
          Subtype.ext (map_add e r₁.1 r₂.1), map_add, map_add]
      map_smul' := fun a r ↦ by
        rw [show (⟨e (a • r).1, (a • r).2⟩ : J) = e a • ⟨e r.1, r.2⟩ from
          Subtype.ext (map_mul e a r.1), φ.map_smul]
        change e.symm (e a * φ ⟨e r.1, r.2⟩) = a * e.symm (φ ⟨e r.1, r.2⟩)
        rw [map_mul, e.symm_apply_apply] }
  obtain ⟨ψ', hψ'⟩ := hR I ψ
  let c : R := ψ' 1
  refine ⟨LinearMap.mulRight S (e c), fun s hs ↦ ?_⟩
  have hsI : e.symm s ∈ I := by change e (e.symm s) ∈ J; simpa using hs
  have h1 : ψ ⟨e.symm s, hsI⟩ = e.symm s * c := by
    rw [← hψ' (e.symm s) hsI]; simpa [c] using ψ'.map_smul (e.symm s) 1
  simpa [ψ] using (congrArg e h1).symm

private def opOpRingEquiv (R : Type u) [Ring R] : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun r := MulOpposite.op (MulOpposite.op r)
  invFun z := MulOpposite.unop (MulOpposite.unop z)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private lemma counterexample_rem_4_6_of_ringEquiv {S : Type} [Ring S]
    (e : TszeEndOpRat ≃+* S) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module S M),
      Module.Finite S M ∧ IsTight S M ∧ IsQuasiTight S M ∧ ¬ IsWeaklyInjective S M := by
  let t0 : TszeEndOpRat := TrivSqZeroExt.inr 1
  let t : S := e t0
  let I : Ideal S :=
    { carrier := {s | (e.symm s).fst = 0}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by simpa using congrArg₂ (· + ·) ha hb
      smul_mem' := fun r s hs ↦ by
        change (e.symm (r * s)).fst = 0; rw [map_mul, TrivSqZeroExt.fst_mul, hs, mul_zero] }
  let M := ↥I × S
  have h1A_ne : (1 : EndOpRat) ≠ 0 := fun h0 ↦ by
    have h1B : (LinearMap.id : Module.End ℚ RatSeq) = 0 := congrArg MulOpposite.unop h0
    have he0 := congrArg (fun f : RatSeq ↦ f 0) (LinearMap.congr_fun h1B (Finsupp.single 0 1))
    norm_num at he0
  have ht_mem : t ∈ I := by change (e.symm t).fst = 0; simp [t, t0]
  have hI_fg : I.FG := by
    refine ⟨{t}, le_antisymm (Ideal.span_le.mpr (by simpa using ht_mem)) ?_⟩
    intro s (hs : (e.symm s).fst = 0)
    have he_eq : e.symm s = TrivSqZeroExt.inl (e.symm s).snd * t0 := by ext <;> simp [t0, hs]
    rw [show s = e (TrivSqZeroExt.inl (e.symm s).snd) * t by
      rw [← map_mul, ← he_eq, e.apply_symm_apply]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have : Module.Finite S I := Module.Finite.iff_fg.mpr hI_fg
  have hM_fin : Module.Finite S M := inferInstance
  have : Module.Injective S S := (baer_of_ringEquiv e (baer_tsze_self baer_endOpRat)).injective
  have hI_ess : TauCeti.IsEssential (I : Submodule S S) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]; intro s hs0
    by_cases hfst : (e.symm s).fst = 0
    · exact ⟨1, by change (e.symm (1 * s)).fst = 0; simp [hfst], by simpa using hs0⟩
    · refine ⟨t, ?_, fun hmul ↦ hfst ?_⟩
      · change (e.symm (t * s)).fst = 0; rw [map_mul, e.symm_apply_apply]; simp [t0]
      · have hts : t0 * e.symm s = 0 := by simpa [t] using congrArg e.symm hmul
        simpa [t0, TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd hts
  let E := S × S
  let ε : M →ₗ[S] E := LinearMap.prodMap I.subtype LinearMap.id
  have hε : TauCeti.IsInjectiveEnvelope ε :=
    isInjectiveEnvelope_prodMap (TauCeti.isInjectiveEnvelope_subtype_iff.mpr hI_ess)
      TauCeti.isInjectiveEnvelope_id
  let U0 : S := e (TrivSqZeroExt.inl (MulOpposite.op splitEvenIncl))
  let U1 : S := e (TrivSqZeroExt.inl (MulOpposite.op splitOddIncl))
  let V0 : S := e (TrivSqZeroExt.inl (MulOpposite.op splitEvenProj))
  let V1 : S := e (TrivSqZeroExt.inl (MulOpposite.op splitOddProj))
  have hUV0 : U0 * V0 = 1 := by
    have hmul : MulOpposite.op splitEvenIncl * MulOpposite.op splitEvenProj = (1 : EndOpRat) :=
      MulOpposite.unop_injective splitEvenProj_comp_incl
    rw [← map_mul, ← TrivSqZeroExt.inl_mul, hmul, TrivSqZeroExt.inl_one, map_one]
  have hUV1 : U1 * V1 = 1 := by
    have hmul : MulOpposite.op splitOddIncl * MulOpposite.op splitOddProj = (1 : EndOpRat) :=
      MulOpposite.unop_injective splitOddProj_comp_incl
    rw [← map_mul, ← TrivSqZeroExt.inl_mul, hmul, TrivSqZeroExt.inl_one, map_one]
  have hU0V1 : U0 * V1 = 0 := by
    have hmul : MulOpposite.op splitEvenIncl * MulOpposite.op splitOddProj = (0 : EndOpRat) :=
      MulOpposite.unop_injective splitOddProj_comp_evenIncl
    rw [← map_mul, ← TrivSqZeroExt.inl_mul, hmul, TrivSqZeroExt.inl_zero, map_zero]
  have hU1V0 : U1 * V0 = 0 := by
    have hmul : MulOpposite.op splitOddIncl * MulOpposite.op splitEvenProj = (0 : EndOpRat) :=
      MulOpposite.unop_injective splitEvenProj_comp_oddIncl
    rw [← map_mul, ← TrivSqZeroExt.inl_mul, hmul, TrivSqZeroExt.inl_zero, map_zero]
  have hVU : V0 * U0 + V1 * U1 = 1 := by
    have hadd : MulOpposite.op splitEvenProj * MulOpposite.op splitEvenIncl +
        MulOpposite.op splitOddProj * MulOpposite.op splitOddIncl = (1 : EndOpRat) :=
      MulOpposite.unop_injective splitIncl_proj_sum
    rw [← map_mul, ← map_mul, ← map_add, ← TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_mul,
      ← TrivSqZeroExt.inl_add, hadd, TrivSqZeroExt.inl_one, map_one]
  let eE : S ≃ₗ[S] E :=
    { toFun := fun r ↦ (r * V0, r * V1)
      invFun := fun p ↦ p.1 * U0 + p.2 * U1
      left_inv := fun r ↦ by dsimp only; rw [mul_assoc, mul_assoc, ← mul_add, hVU, mul_one]
      right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp [add_mul, mul_assoc, hUV0, hUV1, hU0V1, hU1V0]
      map_add' := fun _ _ ↦ by ext <;> exact add_mul _ _ _
      map_smul' := fun _ _ ↦ by ext <;> exact mul_assoc _ _ _ }
  let ιEM : E →ₗ[S] M := LinearMap.inr S ↥I S ∘ₗ eE.symm.toLinearMap
  have hTight : IsTight S M := by
    rw [isTight_def]; intro N _ _ _; rw [isRelTight_iff_of_isInjectiveEnvelope hε]
    exact fun K ⟨f, hf⟩ ↦ ⟨ιEM ∘ₗ f, (LinearMap.inr_injective.comp eE.symm.injective).comp hf⟩
  have hnotWeak : ¬ IsWeaklyInjective S M := by
    intro hW
    obtain ⟨X, hX, ⟨eXM⟩⟩ :=
      (isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε).mp (hW.rel (N := E)) LinearMap.id
    have hXtop : X = ⊤ := top_unique (LinearMap.range_id.symm.le.trans hX)
    let Ψ : E ≃ₗ[S] M :=
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ X hXtop.symm)).trans eXM
    let m0 : M := (⟨t, ht_mem⟩, 0)
    have htm0 : t • m0 = 0 := Prod.ext (Subtype.ext (e.symm.injective (by
      change e.symm (t * t) = e.symm 0
      rw [map_mul, e.symm_apply_apply, map_zero]; exact TrivSqZeroExt.inr_mul_inr _ 1 1)))
      (mul_zero t)
    let y0 : E := Ψ.symm m0
    have hty0 : t • y0 = 0 := by rw [← Ψ.symm.map_smul, htm0, map_zero]
    have hy_fst : ∀ y : S, t * y = 0 → (e.symm y).fst = 0 := fun y hy ↦ by
      have hy' := congrArg e.symm hy
      rw [map_mul, e.symm_apply_apply, map_zero] at hy'
      simpa [t0, TrivSqZeroExt.snd_mul] using congrArg TrivSqZeroExt.snd hy'
    let z0 : E :=
      (e (TrivSqZeroExt.inl (e.symm y0.1).snd), e (TrivSqZeroExt.inl (e.symm y0.2).snd))
    have htz0 : t • z0 = y0 := by
      ext <;> apply e.symm.injective <;> change e.symm (t * _) = e.symm _ <;>
        rw [map_mul, e.symm_apply_apply, e.symm_apply_apply]
      · ext <;> simp [t0, hy_fst y0.1 (congrArg Prod.fst hty0), TrivSqZeroExt.inr_mul_inl]
      · ext <;> simp [t0, hy_fst y0.2 (congrArg Prod.snd hty0), TrivSqZeroExt.inr_mul_inl]
    have hm0_1 : t • (Ψ z0).1 = ⟨t, ht_mem⟩ :=
      congrArg Prod.fst (by rw [← Ψ.map_smul, htz0, Ψ.apply_symm_apply] : t • Ψ z0 = m0)
    have hts : t * ((Ψ z0).1 : S) = 0 := e.symm.injective (by
      rw [map_mul, e.symm_apply_apply, map_zero]
      have hfst : (e.symm ((Ψ z0).1 : S)).fst = 0 := (Ψ z0).1.2
      ext <;> simp [t0, hfst, TrivSqZeroExt.snd_mul])
    exact h1A_ne (congrArg TrivSqZeroExt.snd
      (e.injective (((congrArg Subtype.val hm0_1).symm.trans hts).trans (map_zero e).symm)))
  exact ⟨M, inferInstance, inferInstance, hM_fin, hTight, hTight.isQuasiTight, hnotWeak⟩

/-- **Counterexample 3 (Refutation of Remark 4.6, Left-Module Form)**:
There exists an associative unital ring `R` and a finitely generated left `R`-module `M` that is
tight and quasi tight, yet not weakly injective. -/
theorem counterexample_rem_4_6_left :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ IsTight R M ∧ IsQuasiTight R M ∧ ¬ IsWeaklyInjective R M :=
  ⟨TszeEndOpRat, inferInstance, counterexample_rem_4_6_of_ringEquiv (RingEquiv.refl TszeEndOpRat)⟩

/-- **Counterexample 3 (Refutation of Remark 4.6, Right-Module Form)**:
There exists an associative unital ring `R₀` and a finitely generated right `R₀`-module `M` that
is tight and quasi tight, yet not weakly injective. -/
theorem counterexample_rem_4_6_right :
    ∃ (R₀ : Type) (_ : Ring R₀) (M : Type) (_ : AddCommGroup M) (_ : Module R₀ᵐᵒᵖ M),
      Module.Finite R₀ᵐᵒᵖ M ∧ IsTight R₀ᵐᵒᵖ M ∧ IsQuasiTight R₀ᵐᵒᵖ M ∧
        ¬ IsWeaklyInjective R₀ᵐᵒᵖ M :=
  ⟨TszeEndOpRatᵐᵒᵖ, inferInstance,
    counterexample_rem_4_6_of_ringEquiv (opOpRingEquiv TszeEndOpRat)⟩

/-! ### Counterexample 4: Minimally Tight & Nonzero-Minimally Tight Counterexamples -/

private lemma not_isNonzeroMinimallyTight_prod_self_of_divisionRing (F : Type u)
    [DivisionRing F] : ¬ IsNonzeroMinimallyTight F (F × F) := by
  classical
  intro h
  have : IsSemisimpleRing F := inferInstance
  have : Module.Injective F (F × F) := Module.injective_of_isSemisimpleRing F (F × F)
  have hε : TauCeti.IsInjectiveEnvelope (LinearMap.id : (F × F) →ₗ[F] (F × F)) :=
    TauCeti.isInjectiveEnvelope_id
  let q : (F ⧸ (⊥ : Ideal F)) ≃ₗ[F] F := Submodule.quotEquivOfEqBot ⊥ rfl
  let f : (F ⧸ (⊥ : Ideal F)) →ₗ[F] (F × F) := LinearMap.inl F F F ∘ₗ q.toLinearMap
  obtain ⟨g, hg⟩ :=
    (isRelNonzeroMinimallyTight_iff_of_isInjectiveEnvelope hε).mp (h.rel (N := F)) ⊥ bot_ne_top
      ⟨f, LinearMap.inl_injective.comp q.injective⟩
  let v : F × F := g 1
  let w : F × F := if v.1 = 0 then (1, 0) else (0, 1)
  have hw0 : w ≠ 0 := by by_cases hv1 : v.1 = 0 <;> simp [w, hv1]
  let L : Submodule F (F × F) := Submodule.span F {w}
  have hL_ne : L ≠ ⊥ := fun hbot ↦ hw0 (by
    have hmem : w ∈ L := Submodule.mem_span_singleton_self w
    rwa [hbot, Submodule.mem_bot] at hmem)
  have hdisj : LinearMap.range g ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨⟨x, rfl⟩, hyL⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hyL
    have hmk : (Submodule.Quotient.mk r : F ⧸ (⊥ : Ideal F)) = r • (1 : F ⧸ (⊥ : Ideal F)) := by
      change Submodule.Quotient.mk r = r • Submodule.Quotient.mk 1
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [hmk, g.map_smul] at hs ⊢
    change r • v ∈ (⊥ : Submodule F (F × F)); rw [Submodule.mem_bot]
    by_cases hv1 : v.1 = 0
    · have hs' : s • (1, 0) = r • v := by simpa [w, hv1] using hs
      have hfst : s * 1 = r * v.1 := congrArg Prod.fst hs'
      simp only [hv1, mul_zero, mul_one] at hfst; rw [← hs, hfst, zero_smul]
    · have hs' : s • (0, 1) = r • v := by simpa [w, hv1] using hs
      have hfst : s * 0 = r * v.1 := congrArg Prod.fst hs'
      rw [mul_zero, eq_comm, mul_eq_zero] at hfst
      rcases hfst with rfl | h0
      · rw [zero_smul]
      · exact (hv1 h0).elim
  exact hL_ne ((TauCeti.isEssential_iff.mp hg.isEssential_range) L hdisj)

/-- **Counterexample 4 (Literal Corollary 4.19, Left-Module Form)**:
Over `ℚ`, `ℚ` is injective and weakly injective, yet not literally minimally tight. -/
theorem counterexample_cor_4_19_literal :
    Module.Injective ℚ ℚ ∧ IsWeaklyInjective ℚ ℚ ∧ ¬ IsMinimallyTight ℚ ℚ := by
  have : IsSemisimpleRing ℚ := inferInstance
  have : Module.Injective ℚ ℚ := Module.injective_of_isSemisimpleRing ℚ ℚ
  exact ⟨inferInstance, isWeaklyInjective_of_injective,
    fun h ↦ not_subsingleton ℚ (isMinimallyTight_iff_subsingleton.mp h)⟩

/-- **Counterexample 4 (Literal Corollary 4.19, Right-Module Form)**:
Over `ℚᵐᵒᵖ`, `ℚᵐᵒᵖ` is injective and weakly injective, yet not literally minimally tight. -/
theorem counterexample_cor_4_19_literal_right :
    Module.Injective ℚᵐᵒᵖ ℚᵐᵒᵖ ∧ IsWeaklyInjective ℚᵐᵒᵖ ℚᵐᵒᵖ ∧ ¬ IsMinimallyTight ℚᵐᵒᵖ ℚᵐᵒᵖ := by
  have : IsSemisimpleRing ℚᵐᵒᵖ := inferInstance
  have : Module.Injective ℚᵐᵒᵖ ℚᵐᵒᵖ := Module.injective_of_isSemisimpleRing ℚᵐᵒᵖ ℚᵐᵒᵖ
  exact ⟨inferInstance, isWeaklyInjective_of_injective,
    fun h ↦ not_subsingleton ℚᵐᵒᵖ (isMinimallyTight_iff_subsingleton.mp h)⟩

/-- **Counterexample 4 (Refutation of Corollary 4.19 & Theorem 4.25(5), Left-Module Form)**:
Over the q.f.d. field `ℚ`, `ℚ × ℚ` is finitely generated, injective, weakly injective, tight,
essentially tight, and quasi tight, yet is not nonzero-minimally tight. -/
theorem counterexample_cor_4_19_and_thm_4_25_nonzero :
    IsLeftQfd ℚ ∧ Module.Finite ℚ (ℚ × ℚ) ∧ Module.Injective ℚ (ℚ × ℚ) ∧
      IsWeaklyInjective ℚ (ℚ × ℚ) ∧ IsTight ℚ (ℚ × ℚ) ∧ IsEssentiallyTight ℚ (ℚ × ℚ) ∧
      IsQuasiTight ℚ (ℚ × ℚ) ∧ ¬ IsNonzeroMinimallyTight ℚ (ℚ × ℚ) := by
  have : IsSemisimpleRing ℚ := inferInstance
  have : Module.Injective ℚ (ℚ × ℚ) := Module.injective_of_isSemisimpleRing ℚ (ℚ × ℚ)
  have hWeak : IsWeaklyInjective ℚ (ℚ × ℚ) := isWeaklyInjective_of_injective
  exact ⟨isLeftQfd_of_isNoetherianRing, inferInstance, inferInstance, hWeak, hWeak.isTight,
    hWeak.isEssentiallyTight, hWeak.isQuasiTight,
    not_isNonzeroMinimallyTight_prod_self_of_divisionRing ℚ⟩

/-- **Counterexample 4 (Refutation of Corollary 4.19 & Theorem 4.25(5), Right-Module Form)**:
Over the right q.f.d. field `ℚ`, `ℚᵐᵒᵖ × ℚᵐᵒᵖ` is finitely generated, injective, weakly injective,
tight, essentially tight, and quasi tight, yet is not nonzero-minimally tight. -/
theorem counterexample_cor_4_19_and_thm_4_25_nonzero_right :
    IsRightQfd ℚ ∧ Module.Finite ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧ Module.Injective ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧
      IsWeaklyInjective ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧ IsTight ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧
      IsEssentiallyTight ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧ IsQuasiTight ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) ∧
      ¬ IsNonzeroMinimallyTight ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) := by
  have : IsSemisimpleRing ℚᵐᵒᵖ := inferInstance
  have : Module.Injective ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) :=
    Module.injective_of_isSemisimpleRing ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ)
  have hWeak : IsWeaklyInjective ℚᵐᵒᵖ (ℚᵐᵒᵖ × ℚᵐᵒᵖ) := isWeaklyInjective_of_injective
  exact ⟨isRightQfd_of_isNoetherianRing_mulOpposite, inferInstance, inferInstance, hWeak,
    hWeak.isTight, hWeak.isEssentiallyTight, hWeak.isQuasiTight,
    not_isNonzeroMinimallyTight_prod_self_of_divisionRing ℚᵐᵒᵖ⟩

/-- **Refutation of Literal Theorem 4.22 (Left-Module Form)**:
`ZMod 4` is a left Artinian left CEP ring whose indecomposable projective module `ZMod 4` is not
literally minimally `ZMod 4`-tight. -/
theorem counterexample_thm_4_22_literal_zmod_four :
    Ring.IsLeftCEPRing (ZMod 4) ∧ IsArtinianRing (ZMod 4) ∧ Module.Projective (ZMod 4) (ZMod 4) ∧
      TauCeti.IsIndecomposableModule (ZMod 4) (ZMod 4) ∧
      ¬ IsRelMinimallyTight (ZMod 4) (ZMod 4) (ZMod 4) := by
  have hw := witness_nonvacuous_zmod_four
  have : Nontrivial (ZMod 4) := hw.1
  exact ⟨hw.2.2.2.2.1, hw.2.2.1, inferInstance,
    isIndecomposableModule_of_isUniform hw.2.2.2.2.2.2.1,
    fun h ↦ not_subsingleton (ZMod 4) (isRelMinimallyTight_iff_subsingleton.mp h)⟩

/-- **Refutation of Literal Theorem 4.22 (Right-Module Form)**:
`ZMod 4` is a right Artinian right CEP ring whose indecomposable projective right module
`(ZMod 4)ᵐᵒᵖ` is not literally minimally `(ZMod 4)ᵐᵒᵖ`-tight. -/
theorem counterexample_thm_4_22_literal_zmod_four_right :
    Ring.IsRightCEPRing (ZMod 4) ∧ IsArtinianRing (ZMod 4)ᵐᵒᵖ ∧
      Module.Projective (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      TauCeti.IsIndecomposableModule (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ ∧
      ¬ IsRelMinimallyTight (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ (ZMod 4)ᵐᵒᵖ := by
  have hw := witness_nonvacuous_zmod_four_right
  have : Nontrivial (ZMod 4)ᵐᵒᵖ := hw.1
  exact ⟨hw.2.2.2.1, hw.2.1, inferInstance,
    isIndecomposableModule_of_isUniform hw.2.2.2.2.2.1,
    fun h ↦ not_subsingleton (ZMod 4)ᵐᵒᵖ (isRelMinimallyTight_iff_subsingleton.mp h)⟩

/-! ### Universal Refutation of Theorem 4.23 and Theorem 4.24(15–18) -/

private lemma isUniform_of_isSimpleModule {R : Type u} {S : Type u} [Ring R]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] : Module.IsUniform R S := by
  rw [Module.isUniform_iff_inf_ne_bot]
  refine ⟨IsSimpleModule.nontrivial R S, fun A B hA hB ↦ ?_⟩
  rcases eq_bot_or_eq_top A with rfl | rfl
  · exact absurd rfl hA
  · rcases eq_bot_or_eq_top B with rfl | rfl
    · exact absurd rfl hB
    · simp [top_ne_bot]

private lemma exists_dfinsupp_indec_injective_not_minimallyTight (R : Type u) [Ring R]
    [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i)),
      (∀ i, Module.Injective R (E i) ∧ TauCeti.IsIndecomposableModule R (E i)) ∧
      Module.Injective R (Π₀ i, E i) ∧
      IsWeaklyInjective R (Π₀ i, E i) ∧
      ¬ IsRelNonzeroMinimallyTight R (Π₀ i, E i) R ∧
      ¬ IsNonzeroMinimallyTight R (Π₀ i, E i) ∧
      ¬ IsRelMinimallyTight R (Π₀ i, E i) R ∧
      ¬ IsMinimallyTight R (Π₀ i, E i) := by
  classical
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have hS_simple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
  obtain ⟨E0, hAdd0, hMod0, ε0, hε0⟩ := exists_isInjectiveEnvelope_max R (R ⧸ m)
  have hS_unif : Module.IsUniform R (R ⧸ m) := isUniform_of_isSimpleModule
  have hE0_unif : Module.IsUniform R E0 :=
    (isUniform_iff_of_isEssentialEmbedding (.mk hε0.injective hε0.isEssential_range)).mp hS_unif
  have hE0_inj : Module.Injective R E0 := hε0.moduleInjective
  let ι : Type u := ULift.{u} (Fin 2)
  have hι_fin : Finite ι := Finite.of_equiv (Fin 2) Equiv.ulift.symm
  let i0 : ι := ULift.up 0
  let i1 : ι := ULift.up 1
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have : (0 : Fin 2) = 1 := congrArg ULift.down h; revert this; decide
  let eM : (Π₀ _ : ι, E0) ≃ₗ[R] (E0 × E0) :=
    { toFun := fun x ↦ (x i0, x i1)
      invFun := fun p ↦ DFinsupp.single i0 p.1 + DFinsupp.single i1 p.2
      left_inv := fun x ↦ by
        ext ⟨j⟩
        fin_cases j
        · change (DFinsupp.single i0 (x i0) + DFinsupp.single i1 (x i1) : Π₀ _ : ι, E0) i0 = x i0
          rw [DFinsupp.add_apply, DFinsupp.single_eq_same,
            DFinsupp.single_eq_of_ne hi01, add_zero]
        · change (DFinsupp.single i0 (x i0) + DFinsupp.single i1 (x i1) : Π₀ _ : ι, E0) i1 = x i1
          rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hi01.symm,
            DFinsupp.single_eq_same, zero_add]
      right_inv := fun p ↦ by
        ext
        · change (DFinsupp.single i0 p.1 + DFinsupp.single i1 p.2 : Π₀ _ : ι, E0) i0 = p.1
          rw [DFinsupp.add_apply, DFinsupp.single_eq_same,
            DFinsupp.single_eq_of_ne hi01, add_zero]
        · change (DFinsupp.single i0 p.1 + DFinsupp.single i1 p.2 : Π₀ _ : ι, E0) i1 = p.2
          rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hi01.symm,
            DFinsupp.single_eq_same, zero_add]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hM_inj : Module.Injective R (Π₀ _ : ι, E0) :=
    Module.Injective.of_leftInverse (injective_prod : Module.Injective R (E0 × E0))
      eM.toLinearMap eM.symm.toLinearMap eM.left_inv
  let x1 : E0 := ε0 (Submodule.Quotient.mk 1)
  have hx1_ne : x1 ≠ 0 := fun hx ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m
    ((Submodule.Quotient.mk_eq_zero m).mp (hε0.injective (hx.trans (map_zero ε0).symm)))
    isUnit_one)
  have hnotRelNonzero : ¬ IsRelNonzeroMinimallyTight R (Π₀ _ : ι, E0) R := by
    intro hMin
    let l0 : E0 →ₗ[R] (Π₀ _ : ι, E0) := DFinsupp.lsingle (R := R) (M := fun _ : ι ↦ E0) i0
    let l1 : E0 →ₗ[R] (Π₀ _ : ι, E0) := DFinsupp.lsingle (R := R) (M := fun _ : ι ↦ E0) i1
    have hεM : TauCeti.IsInjectiveEnvelope (LinearMap.id : (Π₀ _ : ι, E0) →ₗ[R] _) :=
      TauCeti.isInjectiveEnvelope_id
    obtain ⟨g, hg⟩ := (isRelNonzeroMinimallyTight_iff_of_isInjectiveEnvelope hεM).mp
      hMin m hm.ne_top ⟨l0 ∘ₗ ε0, DFinsupp.single_injective.comp hε0.injective⟩
    have hM_unif : Module.IsUniform R (Π₀ _ : ι, E0) :=
      (isUniform_iff_of_isEssentialEmbedding hg).mp hS_unif
    have hA_ne : LinearMap.range l0 ≠ ⊥ := fun hbot ↦ hx1_ne (by
      have hmem : DFinsupp.single i0 x1 ∈ LinearMap.range l0 := ⟨x1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrArg (fun z : (Π₀ _ : ι, E0) ↦ z i0) hmem
      rwa [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h0)
    have hB_ne : LinearMap.range l1 ≠ ⊥ := fun hbot ↦ hx1_ne (by
      have hmem : DFinsupp.single i1 x1 ∈ LinearMap.range l1 := ⟨x1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h0 := congrArg (fun z : (Π₀ _ : ι, E0) ↦ z i1) hmem
      rwa [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h0)
    have hAB : LinearMap.range l0 ⊓ LinearMap.range l1 = ⊥ := by
      rw [eq_bot_iff]; rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; rw [Submodule.mem_bot]
      change DFinsupp.single i0 a = z at ha
      change DFinsupp.single i1 b = z at hb
      have h0 := congrArg (fun w : (Π₀ _ : ι, E0) ↦ w i0) (ha.trans hb.symm)
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hi01] at h0
      rw [← ha, h0, DFinsupp.single_zero]
    exact (Module.isUniform_iff_inf_ne_bot.mp hM_unif).2 hA_ne hB_ne hAB
  have : Nontrivial (Π₀ _ : ι, E0) := ⟨⟨DFinsupp.single i0 x1, 0, fun h ↦ hx1_ne (by
    have h0 := congrArg (fun w : (Π₀ _ : ι, E0) ↦ w i0) h
    rwa [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h0)⟩⟩
  exact ⟨ι, hι_fin, fun _ ↦ E0, fun _ ↦ hAdd0, fun _ ↦ hMod0,
    fun _ ↦ ⟨hE0_inj, isIndecomposableModule_of_isUniform hE0_unif⟩,
    hM_inj, isWeaklyInjective_of_injective, hnotRelNonzero,
    fun h ↦ hnotRelNonzero (h.rel (N := R)),
    fun h ↦ not_subsingleton (Π₀ _ : ι, E0) (isRelMinimallyTight_iff_subsingleton.mp h),
    fun h ↦ not_subsingleton (Π₀ _ : ι, E0) (isMinimallyTight_iff_subsingleton.mp h)⟩

/-- **Universal Refutation of Theorem 4.23 & Theorem 4.24(15–18) (Nonzero-Quotient Version,
Left Modules)**: over every nontrivial ring `R`, there exists a finite family of indecomposable
injective left `R`-modules whose direct sum is injective and weakly injective, yet fails both
nonzero-minimally `R`-tightness and nonzero-minimally tightness. -/
theorem not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial
    (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i)),
      (∀ i, Module.Injective R (E i) ∧ TauCeti.IsIndecomposableModule R (E i)) ∧
      Module.Injective R (Π₀ i, E i) ∧
      IsWeaklyInjective R (Π₀ i, E i) ∧
      ¬ IsRelNonzeroMinimallyTight R (Π₀ i, E i) R ∧
      ¬ IsNonzeroMinimallyTight R (Π₀ i, E i) := by
  obtain ⟨ι, hι, E, hAdd, hMod, hind, hInj, hW, hRNM, hNM, _, _⟩ :=
    exists_dfinsupp_indec_injective_not_minimallyTight R
  exact ⟨ι, hι, E, hAdd, hMod, hind, hInj, hW, hRNM, hNM⟩

/-- **Universal Refutation of Theorem 4.23 & Theorem 4.24(15–18) (Literal Version,
Left Modules)**: over every nontrivial ring `R`, there exists a finite family of indecomposable
injective left `R`-modules whose direct sum is injective and weakly injective, yet fails both
literal minimal `R`-tightness and literal minimal tightness. -/
theorem not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial
    (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module R (E i)),
      (∀ i, Module.Injective R (E i) ∧ TauCeti.IsIndecomposableModule R (E i)) ∧
      Module.Injective R (Π₀ i, E i) ∧
      IsWeaklyInjective R (Π₀ i, E i) ∧
      ¬ IsRelMinimallyTight R (Π₀ i, E i) R ∧
      ¬ IsMinimallyTight R (Π₀ i, E i) := by
  obtain ⟨ι, hι, E, hAdd, hMod, hind, hInj, hW, _, _, hRM, hM⟩ :=
    exists_dfinsupp_indec_injective_not_minimallyTight R
  exact ⟨ι, hι, E, hAdd, hMod, hind, hInj, hW, hRM, hM⟩

/-- **Universal Refutation of Theorem 4.23 & Theorem 4.24(15–18) (Nonzero-Quotient Version,
Right Modules)**: right-module counterpart of
`not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial`. -/
theorem not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial_right
    (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module Rᵐᵒᵖ (E i)),
      (∀ i, Module.Injective Rᵐᵒᵖ (E i) ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ (E i)) ∧
      Module.Injective Rᵐᵒᵖ (Π₀ i, E i) ∧
      IsWeaklyInjective Rᵐᵒᵖ (Π₀ i, E i) ∧
      ¬ IsRelNonzeroMinimallyTight Rᵐᵒᵖ (Π₀ i, E i) Rᵐᵒᵖ ∧
      ¬ IsNonzeroMinimallyTight Rᵐᵒᵖ (Π₀ i, E i) :=
  not_forall_dfinsupp_indec_injective_relNonzeroMinimallyTight_of_nontrivial Rᵐᵒᵖ

/-- **Universal Refutation of Theorem 4.23 & Theorem 4.24(15–18) (Literal Version,
Right Modules)**: right-module counterpart of
`not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial`. -/
theorem not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial_right
    (R : Type u) [Ring R] [Nontrivial R] :
    ∃ (ι : Type u) (_ : Finite ι) (E : ι → Type u)
      (_ : ∀ i, AddCommGroup (E i)) (_ : ∀ i, Module Rᵐᵒᵖ (E i)),
      (∀ i, Module.Injective Rᵐᵒᵖ (E i) ∧ TauCeti.IsIndecomposableModule Rᵐᵒᵖ (E i)) ∧
      Module.Injective Rᵐᵒᵖ (Π₀ i, E i) ∧
      IsWeaklyInjective Rᵐᵒᵖ (Π₀ i, E i) ∧
      ¬ IsRelMinimallyTight Rᵐᵒᵖ (Π₀ i, E i) Rᵐᵒᵖ ∧
      ¬ IsMinimallyTight Rᵐᵒᵖ (Π₀ i, E i) :=
  not_forall_dfinsupp_indec_injective_relMinimallyTight_of_nontrivial Rᵐᵒᵖ

end Papers.arxiv_2411_12410

end
