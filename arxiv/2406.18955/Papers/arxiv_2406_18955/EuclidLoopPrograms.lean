module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.EuclidVectorPrograms

/-!
# Euclid-Style Iterative Cauchy and Todd Evaluation Loops in `Arith`

This module implements the `O(log a + 1)` iterative `Arith.iter` loops corresponding to the
Section 3.4 Euclid recursion (`euclidTerms`) for both the Section 3.5 Cauchy denominator-avoidance
bound (`cauchyLoopProg`) and the Section 3.5 / Section 4 Todd summation (`toddLoopProg`).

## Main declarations

- `Papers.arxiv_2406_18955.cauchyLoopProg`: `Arith (ℚ × EuclidArgs) ℚ` program folding
  `cauchyStep` over `neededVecs (euclidTerms ...)` in at most `95 * (Nat.log 2 a + 2)` operations.
- `Papers.arxiv_2406_18955.cauchyLoopProg_computesIn`: exactness and `O(log a + 1)` operation
  bound for `cauchyLoopProg`.
- `Papers.arxiv_2406_18955.toddLoopProg`: `Arith (Q3 × ℚ × EuclidArgs) ℚ` program accumulating
  `evalSimpleTodd ℚ μ` over `euclidTerms ...` in at most `105 * (Nat.log 2 a + 2)` operations.
- `Papers.arxiv_2406_18955.toddLoopProg_computesIn`: exactness and `O(log a + 1)` operation
  bound for `toddLoopProg`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.4 and Section 4 (Theorem 4.1 Steps
    3–5): `cauchyLoopProg`, `cauchyLoopProg_computesIn`, `toddLoopProg`, `toddLoopProg_computesIn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_18955

section EuclidLoopPrograms

private def eA {α : Type} (p : Arith α EuclidArgs) : Arith α ℤ := .comp .fst p
private def eα {α : Type} (p : Arith α EuclidArgs) : Arith α Q3 :=
  .comp .fst (.comp .snd p)
private def eγ {α : Type} (p : Arith α EuclidArgs) : Arith α Q3 :=
  .comp .fst (.comp .snd (.comp .snd p))
private def eβ {α : Type} (p : Arith α EuclidArgs) : Arith α Q3 :=
  .comp .fst (.comp .snd (.comp .snd (.comp .snd p)))
private def em₁ {α : Type} (p : Arith α EuclidArgs) : Arith α Q3 :=
  .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd p))))
private def em₂ {α : Type} (p : Arith α EuclidArgs) : Arith α Q3 :=
  .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd p)))))
private def ec {α : Type} (p : Arith α EuclidArgs) : Arith α ℤ :=
  .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd p))))))
private def er₁ {α : Type} (p : Arith α EuclidArgs) : Arith α ℤ :=
  .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd
    (.comp .snd p)))))))
private def er₂ {α : Type} (p : Arith α EuclidArgs) : Arith α ℤ :=
  .comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd
    (.comp .snd p)))))))

private lemma proj_euclid_fst {α : Type} {f : Arith α EuclidArgs} {x : α} {y : EuclidArgs} {b : ℕ}
    (hf : Arith.ComputesIn f x y b) :
    Arith.ComputesIn (eA f) x y.1 b ∧
    Arith.ComputesIn (eα f) x y.2.1 b ∧
    Arith.ComputesIn (eγ f) x y.2.2.1 b ∧
    Arith.ComputesIn (eβ f) x y.2.2.2.1 b ∧
    Arith.ComputesIn (em₁ f) x y.2.2.2.2.1 b ∧
    Arith.ComputesIn (em₂ f) x y.2.2.2.2.2.1 b ∧
    Arith.ComputesIn (ec f) x y.2.2.2.2.2.2.1 b ∧
    Arith.ComputesIn (er₁ f) x y.2.2.2.2.2.2.2.1 b ∧
    Arith.ComputesIn (er₂ f) x y.2.2.2.2.2.2.2.2 b := by
  have p1 := Arith.computesIn_comp hf Arith.computesIn_snd
  have p2 := Arith.computesIn_comp p1 Arith.computesIn_snd
  have p3 := Arith.computesIn_comp p2 Arith.computesIn_snd
  have p4 := Arith.computesIn_comp p3 Arith.computesIn_snd
  have p5 := Arith.computesIn_comp p4 Arith.computesIn_snd
  have p6 := Arith.computesIn_comp p5 Arith.computesIn_snd
  have p7 := Arith.computesIn_comp p6 Arith.computesIn_snd
  exact
    ⟨Arith.computesIn_comp hf Arith.computesIn_fst,
     Arith.computesIn_comp p1 Arith.computesIn_fst,
     Arith.computesIn_comp p2 Arith.computesIn_fst,
     Arith.computesIn_comp p3 Arith.computesIn_fst,
     Arith.computesIn_comp p4 Arith.computesIn_fst,
     Arith.computesIn_comp p5 Arith.computesIn_fst,
     Arith.computesIn_comp p6 Arith.computesIn_fst,
     Arith.computesIn_comp p7 Arith.computesIn_fst,
     Arith.computesIn_comp p7 Arith.computesIn_snd⟩

private lemma toFin3_sub_zsmul (m α : Q3) (q : ℤ) :
    toFin3 (m.1 - (q : ℚ) * α.1, m.2.1 - (q : ℚ) * α.2.1, m.2.2 - (q : ℚ) * α.2.2) =
      toFin3 m - q • toFin3 α := by
  rw [toFin3_sub m ((q : ℚ) * α.1, (q : ℚ) * α.2.1, (q : ℚ) * α.2.2), toFin3_zsmul]

private def euclidBaseTermProg : Arith EuclidArgs TermQ3 :=
  .pair
    (binP q3SubProg (em₁ .id) (binP q3ZSmulProg (er₁ .id) (eα .id)))
    (.pair
      (binP q3SubProg (em₂ .id) (binP q3ZSmulProg (er₂ .id) (eα .id)))
      (.pair
        (binP q3SubProg (eγ .id) (eα .id))
        (binP q3SubProg (eβ .id) (binP q3ZSmulProg (ec .id) (eα .id)))))

private lemma euclidBaseTermProg_computesIn (a : ℕ) (α γ β m₁ m₂ : Q3) (c : ℕ) (r₁ r₂ : ℤ) :
    ∃ tm₁ tm₂ tω tθ : Q3,
      toFin3 tm₁ = toFin3 m₁ - r₁ • toFin3 α ∧
      toFin3 tm₂ = toFin3 m₂ - r₂ • toFin3 α ∧
      toFin3 tω = toFin3 γ - toFin3 α ∧
      toFin3 tθ = toFin3 β - (c : ℤ) • toFin3 α ∧
      Arith.ComputesIn euclidBaseTermProg
        ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂))) (tm₁, tm₂, tω, tθ) 21 := by
  let tm₁ : Q3 := (m₁.1 - (r₁ : ℚ) * α.1, m₁.2.1 - (r₁ : ℚ) * α.2.1, m₁.2.2 - (r₁ : ℚ) * α.2.2)
  let tm₂ : Q3 := (m₂.1 - (r₂ : ℚ) * α.1, m₂.2.1 - (r₂ : ℚ) * α.2.1, m₂.2.2 - (r₂ : ℚ) * α.2.2)
  let tω : Q3 := (γ.1 - α.1, γ.2.1 - α.2.1, γ.2.2 - α.2.2)
  let tθ : Q3 :=
    (β.1 - ((c : ℤ) : ℚ) * α.1, β.2.1 - ((c : ℤ) : ℚ) * α.2.1, β.2.2 - ((c : ℤ) : ℚ) * α.2.2)
  have h1 : toFin3 tm₁ = toFin3 m₁ - r₁ • toFin3 α := by
    dsimp only [tm₁]; exact toFin3_sub_zsmul m₁ α r₁
  have h2 : toFin3 tm₂ = toFin3 m₂ - r₂ • toFin3 α := by
    dsimp only [tm₂]; exact toFin3_sub_zsmul m₂ α r₂
  have h3 : toFin3 tω = toFin3 γ - toFin3 α := by
    dsimp only [tω]; rw [toFin3_sub]
  have h4 : toFin3 tθ = toFin3 β - (c : ℤ) • toFin3 α := by
    dsimp only [tθ]; exact toFin3_sub_zsmul β α (c : ℤ)
  have hp := proj_euclid_fst
    (Arith.computesIn_id (x := (((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂))) : EuclidArgs)))
  have hcomp : Arith.ComputesIn euclidBaseTermProg
      ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂))) (tm₁, tm₂, tω, tθ) 21 :=
    Arith.computesIn_of_eq (Arith.computesIn_pair
      (computesIn_binP hp.2.2.2.2.1 (computesIn_binP hp.2.2.2.2.2.2.2.1 hp.2.1
        (q3ZSmulProg_computesIn _ _)) (q3SubProg_computesIn _ _))
      (Arith.computesIn_pair
        (computesIn_binP hp.2.2.2.2.2.1 (computesIn_binP hp.2.2.2.2.2.2.2.2 hp.2.1
          (q3ZSmulProg_computesIn _ _)) (q3SubProg_computesIn _ _))
        (Arith.computesIn_pair
          (computesIn_binP hp.2.2.1 hp.2.1 (q3SubProg_computesIn _ _))
          (computesIn_binP hp.2.2.2.1 (computesIn_binP hp.2.2.2.2.2.2.1 hp.2.1
            (q3ZSmulProg_computesIn _ _)) (q3SubProg_computesIn _ _)))))
      (by norm_num)
  exact ⟨tm₁, tm₂, tω, tθ, h1, h2, h3, h4, hcomp⟩

private def euclidBranchProg : Arith EuclidArgs (ℤ × Q3 × Q3 × Q3 × ℤ × ℤ) :=
  letP (binP sremPairProg (ec .id) (eA .id))
    (letP (.pair (binP q3SubProg (eβ .snd) (binP q3ZSmulProg (.comp .fst .fst) (eα .snd)))
        (.comp .intAbs (.comp .snd .fst)))
      (let args : Arith ((Q3 × ℤ) × (ℤ × ℤ) × EuclidArgs) EuclidArgs := .comp .snd .snd
       let c₁ : Arith ((Q3 × ℤ) × (ℤ × ℤ) × EuclidArgs) ℤ := .comp .snd (.comp .fst .snd)
       .cond (binP .intLe (.constInt 0) c₁)
         (letP (.pair (binP remPairProg (er₁ args) (eA args))
             (binP remPairProg (er₂ args) (eA args)))
           (let q₁ := .comp .fst (.comp .fst .fst)
            let t₁ := .comp .snd (.comp .fst .fst)
            let q₂ := .comp .fst (.comp .snd .fst)
            let t₂ := .comp .snd (.comp .snd .fst)
            let prev := .snd
            let args' := .comp .snd (.comp .snd prev)
            let β₁' := .comp .fst (.comp .fst prev)
            let c₂' := .comp .snd (.comp .fst prev)
            .pair c₂' (.pair β₁'
              (.pair (binP q3SubProg (em₁ args') (binP q3ZSmulProg q₁ (eα args')))
                (.pair (binP q3SubProg (em₂ args') (binP q3ZSmulProg q₂ (eα args')))
                  (.pair t₁ t₂))))))
         (letP (.pair (binP remPairProg (binP .intSub (er₂ args) c₁) (eA args))
             (binP remPairProg (binP .intSub (er₁ args) c₁) (eA args)))
           (let q₁ := .comp .fst (.comp .fst .fst)
            let t₁ := .comp .snd (.comp .fst .fst)
            let q₂ := .comp .fst (.comp .snd .fst)
            let t₂ := .comp .snd (.comp .snd .fst)
            let prev := .snd
            let args' := .comp .snd (.comp .snd prev)
            let β₁' := .comp .fst (.comp .fst prev)
            let c₂' := .comp .snd (.comp .fst prev)
            .pair c₂' (.pair (.comp q3NegProg β₁')
              (.pair (binP q3SubProg (binP q3SubProg (em₂ args') β₁')
                  (binP q3ZSmulProg q₁ (eα args')))
                (.pair (binP q3SubProg (binP q3SubProg (em₁ args') β₁')
                    (binP q3ZSmulProg q₂ (eα args')))
                  (.pair t₁ t₂))))))))

private lemma euclidBranchProg_computesIn (a : ℕ) (α γ β m₁ m₂ : Q3) (c : ℕ) (r₁ r₂ : ℤ) :
    let c₁ := sremExp a (c : ℤ)
    let β₁ := toFin3 β - sremQuo a (c : ℤ) • toFin3 α
    let c₂ := c₁.natAbs
    ∃ β₂ m₁' m₂' : Q3,
      toFin3 β₂ = (if 0 ≤ c₁ then β₁ else -β₁) ∧
      toFin3 m₁' = (if 0 ≤ c₁ then toFin3 m₁ - remQuo a r₁ • toFin3 α
        else (toFin3 m₂ - β₁) - remQuo a (r₂ - c₁) • toFin3 α) ∧
      toFin3 m₂' = (if 0 ≤ c₁ then toFin3 m₂ - remQuo a r₂ • toFin3 α
        else (toFin3 m₁ - β₁) - remQuo a (r₁ - c₁) • toFin3 α) ∧
      let t₁ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
      let t₂ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
      Arith.ComputesIn euclidBranchProg ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
        ((c₂ : ℤ), β₂, m₁', m₂', t₁, t₂) 45 := by
  dsimp only
  let ℓ := sremQuo a (c : ℤ)
  let c₁ := sremExp a (c : ℤ)
  let β₁Q : Q3 := (β.1 - (ℓ : ℚ) * α.1, β.2.1 - (ℓ : ℚ) * α.2.1, β.2.2 - (ℓ : ℚ) * α.2.2)
  have hβ1Q : toFin3 β₁Q = toFin3 β - ℓ • toFin3 α := by
    dsimp only [β₁Q]; exact toFin3_sub_zsmul β α ℓ
  let args₀ : EuclidArgs := ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
  have hp0 := (proj_euclid_fst (Arith.computesIn_id (x := args₀)))
  have hsrem := computesIn_binP hp0.2.2.2.2.2.2.1 hp0.1 (sremPairProg_computesIn (c : ℤ) a)
  have hp1 := proj_euclid_fst (Arith.computesIn_snd (x := ((ℓ, c₁), args₀)))
  have hβ₁_c₂ : Arith.ComputesIn
      (.pair (binP q3SubProg (eβ .snd) (binP q3ZSmulProg (.comp .fst .fst) (eα .snd)))
        (.comp .intAbs (.comp .snd .fst))) ((ℓ, c₁), args₀) (β₁Q, |c₁|) 7 :=
    Arith.computesIn_of_eq (Arith.computesIn_pair
      (computesIn_binP hp1.2.2.2.1
        (computesIn_binP (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst)
          hp1.2.1 (q3ZSmulProg_computesIn _ _))
        (q3SubProg_computesIn _ _))
      (Arith.computesIn_comp
        (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd)
        Arith.computesIn_intAbs)) (by norm_num)
  have hc2_abs : |c₁| = (c₁.natAbs : ℤ) := Int.abs_eq_natAbs c₁
  let ctx₂ := ((β₁Q, |c₁|), ((ℓ, c₁), args₀))
  have hc₁_ctx : Arith.ComputesIn (.comp .snd (.comp .fst .snd)) ctx₂ c₁ 0 :=
    Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst)
      Arith.computesIn_snd
  have hcond : Arith.ComputesIn (binP .intLe (.constInt 0) (.comp .snd (.comp .fst .snd)))
      ctx₂ (decide (0 ≤ c₁)) 1 :=
    computesIn_binP (Arith.computesIn_constInt 0) hc₁_ctx Arith.computesIn_intLe
  have hargs_ctx : Arith.ComputesIn (.comp .snd .snd) ctx₂ args₀ 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd
  obtain ⟨h2A, h2α, h2γ, h2β, h2m₁, h2m₂, h2c, h2r₁, h2r₂⟩ := proj_euclid_fst hargs_ctx
  by_cases hc₁ : 0 ≤ c₁
  · dsimp only [c₁] at hc₁
    simp only [hc₁, ↓reduceIte]
    let m₁'Q : Q3 := (m₁.1 - (remQuo a r₁ : ℚ) * α.1, m₁.2.1 - (remQuo a r₁ : ℚ) * α.2.1,
      m₁.2.2 - (remQuo a r₁ : ℚ) * α.2.2)
    let m₂'Q : Q3 := (m₂.1 - (remQuo a r₂ : ℚ) * α.1, m₂.2.1 - (remQuo a r₂ : ℚ) * α.2.1,
      m₂.2.2 - (remQuo a r₂ : ℚ) * α.2.2)
    refine ⟨β₁Q, m₁'Q, m₂'Q, hβ1Q,
      by dsimp only [m₁'Q]; exact toFin3_sub_zsmul m₁ α (remQuo a r₁),
      by dsimp only [m₂'Q]; exact toFin3_sub_zsmul m₂ α (remQuo a r₂), ?_⟩
    have hrem : Arith.ComputesIn
        (.pair (binP remPairProg (er₁ (.comp .snd .snd)) (eA (.comp .snd .snd)))
          (binP remPairProg (er₂ (.comp .snd .snd)) (eA (.comp .snd .snd))))
        ctx₂ ((remQuo a r₁, remExp a r₁), (remQuo a r₂, remExp a r₂)) 8 :=
      Arith.computesIn_of_eq (Arith.computesIn_pair
        (computesIn_binP h2r₁ h2A (remPairProg_computesIn r₁ a))
        (computesIn_binP h2r₂ h2A (remPairProg_computesIn r₂ a))) (by norm_num)
    let ctx₃ := (((remQuo a r₁, remExp a r₁), (remQuo a r₂, remExp a r₂)), ctx₂)
    have hprev3 : Arith.ComputesIn .snd ctx₃ ctx₂ 0 := Arith.computesIn_snd
    have hp3 := proj_euclid_fst (Arith.computesIn_comp
      (Arith.computesIn_comp hprev3 Arith.computesIn_snd) Arith.computesIn_snd :
        Arith.ComputesIn _ ctx₃ args₀ 0)
    have hfst3 : Arith.ComputesIn (.comp .fst .fst) ctx₃ (remQuo a r₁, remExp a r₁) 0 :=
      Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
    have hsnd3 : Arith.ComputesIn (.comp .snd .fst) ctx₃ (remQuo a r₂, remExp a r₂) 0 :=
      Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd
    have hprev_fst : Arith.ComputesIn (.comp .fst .snd) ctx₃ (β₁Q, |c₁|) 0 :=
      Arith.computesIn_comp hprev3 Arith.computesIn_fst
    have hbody : Arith.ComputesIn _ ctx₃
        (|c₁|, β₁Q, m₁'Q, m₂'Q, remExp a r₁, remExp a r₂) 12 :=
      Arith.computesIn_pair
        (Arith.computesIn_comp hprev_fst Arith.computesIn_snd)
        (Arith.computesIn_pair
          (Arith.computesIn_comp hprev_fst Arith.computesIn_fst)
          (Arith.computesIn_pair
            (computesIn_binP hp3.2.2.2.2.1
              (computesIn_binP (Arith.computesIn_comp hfst3 Arith.computesIn_fst)
                hp3.2.1 (q3ZSmulProg_computesIn _ _))
              (q3SubProg_computesIn _ _))
            (Arith.computesIn_pair
              (computesIn_binP hp3.2.2.2.2.2.1
                (computesIn_binP (Arith.computesIn_comp hsnd3 Arith.computesIn_fst)
                  hp3.2.1 (q3ZSmulProg_computesIn _ _))
                (q3SubProg_computesIn _ _))
              (Arith.computesIn_pair
                (Arith.computesIn_comp hfst3 Arith.computesIn_snd)
                (Arith.computesIn_comp hsnd3 Arith.computesIn_snd)))))
    rw [← hc2_abs]
    have hfull : Arith.ComputesIn euclidBranchProg args₀
        (|c₁|, β₁Q, m₁'Q, m₂'Q, remExp a r₁, remExp a r₂) 34 := by
      dsimp only [euclidBranchProg]
      apply Arith.computesIn_of_eq
      · exact computesIn_letP hsrem (computesIn_letP hβ₁_c₂
          (Arith.computesIn_cond_true (by simpa [ctx₂, ℓ, c₁, hc₁] using hcond)
            (computesIn_letP hrem hbody)))
      · norm_num
    exact Arith.computesIn_of_eq hfull (by norm_num)
  · dsimp only [c₁] at hc₁
    simp only [hc₁, ↓reduceIte]
    let β₂Q : Q3 := (0 - β₁Q.1, 0 - β₁Q.2.1, 0 - β₁Q.2.2)
    let t₁ := remExp a (r₂ - c₁)
    let t₂ := remExp a (r₁ - c₁)
    let q₁ := remQuo a (r₂ - c₁)
    let q₂ := remQuo a (r₁ - c₁)
    let m₂b1 : Q3 := (m₂.1 - β₁Q.1, m₂.2.1 - β₁Q.2.1, m₂.2.2 - β₁Q.2.2)
    let m₁b1 : Q3 := (m₁.1 - β₁Q.1, m₁.2.1 - β₁Q.2.1, m₁.2.2 - β₁Q.2.2)
    let m₁'Q : Q3 := (m₂b1.1 - (q₁ : ℚ) * α.1, m₂b1.2.1 - (q₁ : ℚ) * α.2.1,
      m₂b1.2.2 - (q₁ : ℚ) * α.2.2)
    let m₂'Q : Q3 := (m₁b1.1 - (q₂ : ℚ) * α.1, m₁b1.2.1 - (q₂ : ℚ) * α.2.1,
      m₁b1.2.2 - (q₂ : ℚ) * α.2.2)
    refine ⟨β₂Q, m₁'Q, m₂'Q, by dsimp only [β₂Q]; rw [toFin3_neg, hβ1Q],
      by
        dsimp only [m₁'Q]
        rw [toFin3_sub m₂b1 ((q₁ : ℚ) * α.1, (q₁ : ℚ) * α.2.1, (q₁ : ℚ) * α.2.2), toFin3_zsmul]
        dsimp only [m₂b1]; rw [toFin3_sub m₂ β₁Q, hβ1Q],
      by
        dsimp only [m₂'Q]
        rw [toFin3_sub m₁b1 ((q₂ : ℚ) * α.1, (q₂ : ℚ) * α.2.1, (q₂ : ℚ) * α.2.2), toFin3_zsmul]
        dsimp only [m₁b1]; rw [toFin3_sub m₁ β₁Q, hβ1Q],
      ?_⟩
    have hrem : Arith.ComputesIn
        (.pair (binP remPairProg (binP .intSub (er₂ (.comp .snd .snd))
            (.comp .snd (.comp .fst .snd))) (eA (.comp .snd .snd)))
          (binP remPairProg (binP .intSub (er₁ (.comp .snd .snd))
            (.comp .snd (.comp .fst .snd))) (eA (.comp .snd .snd))))
        ctx₂ ((q₁, t₁), (q₂, t₂)) 10 := by
      apply Arith.computesIn_of_eq
      · exact Arith.computesIn_pair
          (computesIn_binP (computesIn_binP h2r₂ hc₁_ctx Arith.computesIn_intSub)
            h2A (remPairProg_computesIn _ a))
          (computesIn_binP (computesIn_binP h2r₁ hc₁_ctx Arith.computesIn_intSub)
            h2A (remPairProg_computesIn _ a))
      · norm_num
    let ctx₃ := (((q₁, t₁), (q₂, t₂)), ctx₂)
    have hprev3 : Arith.ComputesIn .snd ctx₃ ctx₂ 0 := Arith.computesIn_snd
    have hp3 := proj_euclid_fst (Arith.computesIn_comp
      (Arith.computesIn_comp hprev3 Arith.computesIn_snd) Arith.computesIn_snd :
        Arith.ComputesIn _ ctx₃ args₀ 0)
    have hfst3 : Arith.ComputesIn (.comp .fst .fst) ctx₃ (q₁, t₁) 0 :=
      Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
    have hsnd3 : Arith.ComputesIn (.comp .snd .fst) ctx₃ (q₂, t₂) 0 :=
      Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd
    have hprev_fst : Arith.ComputesIn (.comp .fst .snd) ctx₃ (β₁Q, |c₁|) 0 :=
      Arith.computesIn_comp hprev3 Arith.computesIn_fst
    have hβ₁_ctx3 : Arith.ComputesIn (.comp .fst (.comp .fst .snd)) ctx₃ β₁Q 0 :=
      Arith.computesIn_comp hprev_fst Arith.computesIn_fst
    have hbody : Arith.ComputesIn _ ctx₃ (|c₁|, β₂Q, m₁'Q, m₂'Q, t₁, t₂) 21 :=
      Arith.computesIn_pair
        (Arith.computesIn_comp hprev_fst Arith.computesIn_snd)
        (Arith.computesIn_pair
          (Arith.computesIn_comp hβ₁_ctx3 (q3NegProg_computesIn β₁Q))
          (Arith.computesIn_pair
            (computesIn_binP (computesIn_binP hp3.2.2.2.2.2.1 hβ₁_ctx3 (q3SubProg_computesIn _ _))
              (computesIn_binP (Arith.computesIn_comp hfst3 Arith.computesIn_fst)
                hp3.2.1 (q3ZSmulProg_computesIn _ _))
              (q3SubProg_computesIn _ _))
            (Arith.computesIn_pair
              (computesIn_binP (computesIn_binP hp3.2.2.2.2.1 hβ₁_ctx3 (q3SubProg_computesIn _ _))
                (computesIn_binP (Arith.computesIn_comp hsnd3 Arith.computesIn_fst)
                  hp3.2.1 (q3ZSmulProg_computesIn _ _))
                (q3SubProg_computesIn _ _))
              (Arith.computesIn_pair
                (Arith.computesIn_comp hfst3 Arith.computesIn_snd)
                (Arith.computesIn_comp hsnd3 Arith.computesIn_snd)))))
    rw [← hc2_abs]
    have hfull : Arith.ComputesIn euclidBranchProg args₀
        (|c₁|, β₂Q, m₁'Q, m₂'Q, t₁, t₂) 45 := by
      dsimp only [euclidBranchProg]
      apply Arith.computesIn_of_eq
      · exact computesIn_letP hsrem (computesIn_letP hβ₁_c₂
          (Arith.computesIn_cond_false (by simpa [ctx₂, ℓ, c₁, hc₁] using hcond)
            (computesIn_letP hrem hbody)))
      · norm_num
    exact hfull

private def euclidAdvanceProg : Arith EuclidArgs (EuclidArgs × TermQ3) :=
  let c₂ := .comp .fst .fst
  let β₂ := .comp .fst (.comp .snd .fst)
  let m₁' := .comp .fst (.comp .snd (.comp .snd .fst))
  let m₂' := .comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))
  let t₁ := .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))
  let t₂ := .comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))
  let args := .snd
  let nextArgs : Arith ((ℤ × Q3 × Q3 × Q3 × ℤ × ℤ) × EuclidArgs) EuclidArgs :=
    .pair c₂ (.pair β₂ (.pair (eγ args) (.pair (eα args)
      (.pair m₂' (.pair m₁' (.pair (eA args) (.pair t₂ t₁)))))))
  let tm₁ := binP q3SubProg m₂' (binP q3ZSmulProg t₂ (eγ args))
  let tm₂ := binP q3SubProg m₁' (binP q3ZSmulProg t₁ (eγ args))
  let tω := binP q3SubProg (eα args) (binP q3ZSmulProg (eA args) (eγ args))
  let tθ := binP q3SubProg β₂ (binP q3ZSmulProg c₂ (eγ args))
  letP euclidBranchProg (.pair nextArgs (.pair tm₁ (.pair tm₂ (.pair tω tθ))))

private lemma euclidAdvanceProg_computesIn (a : ℕ) (α γ β m₁ m₂ : Q3) (c : ℕ) (r₁ r₂ : ℤ) :
    let c₁ := sremExp a (c : ℤ)
    let β₁ := toFin3 β - sremQuo a (c : ℤ) • toFin3 α
    let c₂ := c₁.natAbs
    let t₁ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
    let t₂ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
    ∃ β₂ m₁' m₂' tm₁ tm₂ tω tθ : Q3,
      toFin3 β₂ = (if 0 ≤ c₁ then β₁ else -β₁) ∧
      toFin3 m₁' = (if 0 ≤ c₁ then toFin3 m₁ - remQuo a r₁ • toFin3 α
        else (toFin3 m₂ - β₁) - remQuo a (r₂ - c₁) • toFin3 α) ∧
      toFin3 m₂' = (if 0 ≤ c₁ then toFin3 m₂ - remQuo a r₂ • toFin3 α
        else (toFin3 m₁ - β₁) - remQuo a (r₁ - c₁) • toFin3 α) ∧
      toFin3 tm₁ = toFin3 m₂' - t₂ • toFin3 γ ∧
      toFin3 tm₂ = toFin3 m₁' - t₁ • toFin3 γ ∧
      toFin3 tω = toFin3 α - (a : ℤ) • toFin3 γ ∧
      toFin3 tθ = toFin3 β₂ - (c₂ : ℤ) • toFin3 γ ∧
      Arith.ComputesIn euclidAdvanceProg ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
        (((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ), t₂, t₁))), (tm₁, tm₂, tω, tθ)) 69 := by
  dsimp only
  obtain ⟨β₂, m₁', m₂', hβ₂, hm₁', hm₂', hbr⟩ :=
    euclidBranchProg_computesIn a α γ β m₁ m₂ c r₁ r₂
  let c₁ := sremExp a (c : ℤ)
  let c₂ := c₁.natAbs
  let t₁ := if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)
  let t₂ := if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)
  let tm₁ : Q3 := (m₂'.1 - (t₂ : ℚ) * γ.1, m₂'.2.1 - (t₂ : ℚ) * γ.2.1, m₂'.2.2 - (t₂ : ℚ) * γ.2.2)
  let tm₂ : Q3 := (m₁'.1 - (t₁ : ℚ) * γ.1, m₁'.2.1 - (t₁ : ℚ) * γ.2.1, m₁'.2.2 - (t₁ : ℚ) * γ.2.2)
  let tω : Q3 :=
    (α.1 - ((a : ℤ) : ℚ) * γ.1, α.2.1 - ((a : ℤ) : ℚ) * γ.2.1, α.2.2 - ((a : ℤ) : ℚ) * γ.2.2)
  let tθ : Q3 := (β₂.1 - ((c₂ : ℤ) : ℚ) * γ.1, β₂.2.1 - ((c₂ : ℤ) : ℚ) * γ.2.1,
    β₂.2.2 - ((c₂ : ℤ) : ℚ) * γ.2.2)
  have htm1 : toFin3 tm₁ = toFin3 m₂' - t₂ • toFin3 γ := by
    dsimp only [tm₁]
    rw [toFin3_sub m₂' ((t₂ : ℚ) * γ.1, (t₂ : ℚ) * γ.2.1, (t₂ : ℚ) * γ.2.2), toFin3_zsmul]
  have htm2 : toFin3 tm₂ = toFin3 m₁' - t₁ • toFin3 γ := by
    dsimp only [tm₂]
    rw [toFin3_sub m₁' ((t₁ : ℚ) * γ.1, (t₁ : ℚ) * γ.2.1, (t₁ : ℚ) * γ.2.2), toFin3_zsmul]
  have htω : toFin3 tω = toFin3 α - (a : ℤ) • toFin3 γ := by
    dsimp only [tω]
    rw [toFin3_sub α (((a : ℤ) : ℚ) * γ.1, ((a : ℤ) : ℚ) * γ.2.1, ((a : ℤ) : ℚ) * γ.2.2),
      toFin3_zsmul]
  have htθ : toFin3 tθ = toFin3 β₂ - (c₂ : ℤ) • toFin3 γ := by
    dsimp only [tθ]
    rw [toFin3_sub β₂ (((c₂ : ℤ) : ℚ) * γ.1, ((c₂ : ℤ) : ℚ) * γ.2.1, ((c₂ : ℤ) : ℚ) * γ.2.2),
      toFin3_zsmul]
  let args₀ : EuclidArgs := ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
  let ctx := (((c₂ : ℤ), β₂, m₁', m₂', t₁, t₂), args₀)
  have hp := proj_euclid_fst (Arith.computesIn_snd (x := ctx))
  have s₁ : Arith.ComputesIn .fst ctx ((c₂ : ℤ), β₂, m₁', m₂', t₁, t₂) 0 := Arith.computesIn_fst
  have s₂ := Arith.computesIn_comp s₁ Arith.computesIn_snd
  have s₃ := Arith.computesIn_comp s₂ Arith.computesIn_snd
  have s₄ := Arith.computesIn_comp s₃ Arith.computesIn_snd
  have s₅ := Arith.computesIn_comp s₄ Arith.computesIn_snd
  have hc2 := Arith.computesIn_comp s₁ Arith.computesIn_fst
  have hβ2 := Arith.computesIn_comp s₂ Arith.computesIn_fst
  have hm1 := Arith.computesIn_comp s₃ Arith.computesIn_fst
  have hm2 := Arith.computesIn_comp s₄ Arith.computesIn_fst
  have ht1 := Arith.computesIn_comp s₅ Arith.computesIn_fst
  have ht2 := Arith.computesIn_comp s₅ Arith.computesIn_snd
  have hbody : Arith.ComputesIn _ ctx
      (((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ), t₂, t₁))), (tm₁, tm₂, tω, tθ)) 24 :=
    Arith.computesIn_pair
      (Arith.computesIn_pair hc2 (Arith.computesIn_pair hβ2 (Arith.computesIn_pair hp.2.2.1
        (Arith.computesIn_pair hp.2.1 (Arith.computesIn_pair hm2 (Arith.computesIn_pair hm1
          (Arith.computesIn_pair hp.1 (Arith.computesIn_pair ht2 ht1))))))))
      (Arith.computesIn_pair
        (computesIn_binP hm2 (computesIn_binP ht2 hp.2.2.1 (q3ZSmulProg_computesIn _ _))
          (q3SubProg_computesIn _ _))
        (Arith.computesIn_pair
          (computesIn_binP hm1 (computesIn_binP ht1 hp.2.2.1 (q3ZSmulProg_computesIn _ _))
            (q3SubProg_computesIn _ _))
          (Arith.computesIn_pair
            (computesIn_binP hp.2.1 (computesIn_binP hp.1 hp.2.2.1 (q3ZSmulProg_computesIn _ _))
              (q3SubProg_computesIn _ _))
            (computesIn_binP hβ2 (computesIn_binP hc2 hp.2.2.1 (q3ZSmulProg_computesIn _ _))
              (q3SubProg_computesIn _ _)))))
  exact ⟨β₂, m₁', m₂', tm₁, tm₂, tω, tθ, hβ₂, hm₁', hm₂', htm1, htm2, htω, htθ,
    Arith.computesIn_of_eq (computesIn_letP hbr hbody) (by norm_num)⟩

private def cauchyLoopStep : Arith (ℚ × EuclidArgs) ((ℚ × EuclidArgs) ⊕ ℚ) :=
  .cond (binP .intEq (eA .snd) (.constInt 0))
    (.comp .inr .fst)
    (.cond (binP .intEq (eA .snd) (.constInt 1))
      (.comp .inr (.comp cauchyPairProg (.pair .fst
        (.pair (binP q3SubProg (eγ .snd) (eα .snd))
          (binP q3SubProg (eβ .snd) (binP q3ZSmulProg (ec .snd) (eα .snd)))))))
      (letP (.comp euclidAdvanceProg .snd)
        (.comp .inl (.pair
          (.comp cauchyPairProg (.pair (.comp .fst .snd)
            (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst))))
              (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))))
          (.comp .fst .fst)))))

/-- Iterative Cauchy-bound loop over `neededVecs (euclidTerms a α γ β m₁ m₂ c r₁ r₂)`. -/
def cauchyLoopProg : Arith (ℚ × EuclidArgs) ℚ := .iter cauchyLoopStep

/-- Exactness and `95 * (Nat.log 2 a + 2)` operation bound for `cauchyLoopProg`. -/
theorem cauchyLoopProg_computesIn :
    ∀ (a : ℕ) (M : ℚ) (α γ β m₁ m₂ : Q3) (c : ℕ) (r₁ r₂ : ℤ),
      Arith.ComputesIn cauchyLoopProg (M, ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂))))
        ((neededVecs (euclidTerms a (toFin3 α) (toFin3 γ) (toFin3 β) (toFin3 m₁) (toFin3 m₂)
          c r₁ r₂)).foldl cauchyStep M)
        (95 * (Nat.log 2 a + 2)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro M α γ β m₁ m₂ c r₁ r₂
    let args : EuclidArgs := ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
    have ha_c : Arith.ComputesIn (binP .intEq (eA .snd) (.constInt 0))
        (M, args) (decide ((a : ℤ) = 0)) 1 :=
      computesIn_binP (proj_euclid_fst Arith.computesIn_snd).1
        (Arith.computesIn_constInt 0) Arith.computesIn_intEq
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [euclidTerms_zero]
      simp only [neededVecs_def, List.flatMap_nil, List.foldl_nil]
      have hstep : Arith.ComputesIn cauchyLoopStep (M, args) (.inr M) 1 :=
        Arith.computesIn_cond_true (by simpa using ha_c)
          (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_inr)
      exact Arith.computesIn_of_eq (Arith.computesIn_iter_done hstep) (by norm_num)
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have ha1_c : Arith.ComputesIn (binP .intEq (eA .snd) (.constInt 1))
          (M, args) (decide ((a : ℤ) = 1)) 1 :=
        computesIn_binP (proj_euclid_fst Arith.computesIn_snd).1
          (Arith.computesIn_constInt 1) Arith.computesIn_intEq
      rcases eq_or_ne a 1 with rfl | ha1
      · rw [euclidTerms_one]
        simp only [neededVecs_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.foldl_cons, List.foldl_nil]
        have hp := proj_euclid_fst (Arith.computesIn_snd (x := (M, args)))
        have hpair := Arith.computesIn_comp (Arith.computesIn_pair Arith.computesIn_fst
          (Arith.computesIn_pair
            (computesIn_binP hp.2.2.1 hp.2.1 (q3SubProg_computesIn _ _))
            (computesIn_binP hp.2.2.2.1
              (computesIn_binP hp.2.2.2.2.2.2.1 hp.2.1 (q3ZSmulProg_computesIn _ _))
              (q3SubProg_computesIn _ _))))
          (cauchyPairProg_computesIn M _ _)
        dsimp only [args] at hpair
        rw [toFin3_sub γ α,
          toFin3_sub β (((c : ℤ) : ℚ) * α.1, ((c : ℤ) : ℚ) * α.2.1, ((c : ℤ) : ℚ) * α.2.2),
          toFin3_zsmul] at hpair
        have hstep : Arith.ComputesIn cauchyLoopStep (M, args)
            (.inr (cauchyStep (cauchyStep M (toFin3 γ - toFin3 α))
              (toFin3 β - (c : ℤ) • toFin3 α))) 27 := by
          dsimp only [cauchyLoopStep]
          apply Arith.computesIn_of_eq
          · exact Arith.computesIn_cond_false (by simpa [args] using ha_c)
              (Arith.computesIn_cond_true (by simpa [args] using ha1_c)
                (Arith.computesIn_comp hpair Arith.computesIn_inr))
          · norm_num
        exact Arith.computesIn_of_eq (Arith.computesIn_iter_done hstep) (by norm_num)
      · rw [euclidTerms_step ha0 ha1]
        simp only [neededVecs_def, List.flatMap_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        obtain ⟨β₂, m₁', m₂', tm₁, tm₂, tω, tθ, hβ₂, hm₁', hm₂', _, _, htω, htθ, hadv⟩ :=
          euclidAdvanceProg_computesIn a α γ β m₁ m₂ c r₁ r₂
        let c₁ := sremExp a (c : ℤ)
        let c₂ := c₁.natAbs
        have hc2_le : c₂ ≤ a / 2 := sremExp_natAbs_le_half ha_pos (c : ℤ)
        have hc2_lt : c₂ < a := hc2_le.trans_lt (Nat.div_lt_self ha_pos Nat.one_lt_two)
        have hstep : Arith.ComputesIn cauchyLoopStep (M, args)
            (.inl (cauchyStep (cauchyStep M (toFin3 tω)) (toFin3 tθ),
              ((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ),
                if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁),
                if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)))))) 87 := by
          let s₀ : EuclidArgs × TermQ3 :=
            (((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ),
              if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁),
              if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)))), (tm₁, tm₂, tω, tθ))
          have f₁ : Arith.ComputesIn .fst (s₀, (M, args)) s₀ 0 := Arith.computesIn_fst
          have f₂ := Arith.computesIn_comp f₁ Arith.computesIn_snd
          have f₃ := Arith.computesIn_comp f₂ Arith.computesIn_snd
          have f₄ := Arith.computesIn_comp f₃ Arith.computesIn_snd
          have hcauchy := Arith.computesIn_comp (Arith.computesIn_pair
            (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst)
            (Arith.computesIn_pair (Arith.computesIn_comp f₄ Arith.computesIn_fst)
              (Arith.computesIn_comp f₄ Arith.computesIn_snd)))
            (cauchyPairProg_computesIn M tω tθ)
          have hbody := Arith.computesIn_comp
            (Arith.computesIn_pair hcauchy (Arith.computesIn_comp f₁ Arith.computesIn_fst))
            (Arith.computesIn_inl (β := ℚ))
          dsimp only [cauchyLoopStep]
          apply Arith.computesIn_of_eq
          · exact Arith.computesIn_cond_false (by simpa [args, ha0] using ha_c)
              (Arith.computesIn_cond_false (by simpa [args, ha1] using ha1_c)
                (computesIn_letP (Arith.computesIn_comp Arith.computesIn_snd hadv) hbody))
          · norm_num
        have hih := ih c₂ hc2_lt (cauchyStep (cauchyStep M (toFin3 tω)) (toFin3 tθ))
          β₂ γ α m₂' m₁' a
          (if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁))
          (if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁))
        dsimp only [c₁, c₂] at hstep hih
        rw [htω, htθ] at hstep hih
        rw [hβ₂] at hstep hih
        rw [hm₁', hm₂', neededVecs_def] at hih
        have hbound : 87 + 95 * (Nat.log 2 c₂ + 2) + 1 ≤ 95 * (Nat.log 2 a + 2) := by
          rcases eq_or_ne c₂ 0 with hc20 | hc20
          · rw [hc20, Nat.log_zero_right]
            have ha_ge2 : 2 ≤ a := by omega
            have hlog1 : 1 ≤ Nat.log 2 a := Nat.log_pos Nat.one_lt_two ha_ge2
            omega
          · have hc2_pos : 0 < c₂ := Nat.pos_of_ne_zero hc20
            have hlog : Nat.log 2 c₂ + 1 ≤ Nat.log 2 a := by
              rw [← Nat.log_mul_base Nat.one_lt_two hc2_pos.ne', mul_comm]
              exact Nat.log_mono_right (by omega)
            omega
        exact Arith.computesIn_of_eq (Arith.computesIn_iter_step hstep hih) hbound

private def toddLoopStep : Arith (Q3 × ℚ × EuclidArgs) ((Q3 × ℚ × EuclidArgs) ⊕ ℚ) :=
  let μ := .fst
  let acc := .comp .fst .snd
  let args := .comp .snd .snd
  .cond (binP .intEq (eA args) (.constInt 0))
    (.comp .inr acc)
    (.cond (binP .intEq (eA args) (.constInt 1))
      (.comp .inr (binP .ratAdd acc
        (.comp evalSimpleToddProg (.pair μ (.comp euclidBaseTermProg args)))))
      (letP (.comp euclidAdvanceProg args)
        (let nextArgs := .comp .fst .fst
         let term := .comp .snd .fst
         let μ' := .comp .fst .snd
         let acc' := .comp .fst (.comp .snd .snd)
         .comp .inl (.pair μ' (.pair
           (binP .ratAdd acc' (.comp evalSimpleToddProg (.pair μ' term))) nextArgs)))))

/-- Iterative Todd summation loop accumulating `evalSimpleTodd ℚ (toFin3 μ)` over
`euclidTerms a α γ β m₁ m₂ c r₁ r₂`. -/
def toddLoopProg : Arith (Q3 × ℚ × EuclidArgs) ℚ := .iter toddLoopStep

/-- Exactness and `105 * (Nat.log 2 a + 2)` operation bound for `toddLoopProg`. -/
theorem toddLoopProg_computesIn :
    ∀ (a : ℕ) (μ : Q3) (acc : ℚ) (α γ β m₁ m₂ : Q3) (c : ℕ) (r₁ r₂ : ℤ),
      Arith.ComputesIn toddLoopProg (μ, acc, ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂))))
        (acc + ((euclidTerms a (toFin3 α) (toFin3 γ) (toFin3 β) (toFin3 m₁) (toFin3 m₂)
          c r₁ r₂).map (evalSimpleTodd ℚ (toFin3 μ))).sum)
        (105 * (Nat.log 2 a + 2)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro μ acc α γ β m₁ m₂ c r₁ r₂
    let args : EuclidArgs := ((a : ℤ), (α, γ, β, m₁, m₂, ((c : ℤ), r₁, r₂)))
    have hargs : Arith.ComputesIn (.comp .snd .snd) (μ, acc, args) args 0 :=
      Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd
    have ha_c : Arith.ComputesIn (binP .intEq (eA (.comp .snd .snd)) (.constInt 0))
        (μ, acc, args) (decide ((a : ℤ) = 0)) 1 :=
      computesIn_binP (proj_euclid_fst hargs).1
        (Arith.computesIn_constInt 0) Arith.computesIn_intEq
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [euclidTerms_zero, List.map_nil, List.sum_nil, add_zero]
      have hstep : Arith.ComputesIn toddLoopStep (μ, acc, args) (.inr acc) 1 :=
        Arith.computesIn_cond_true (by simpa using ha_c)
          (Arith.computesIn_comp
            (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst) Arith.computesIn_inr)
      exact Arith.computesIn_of_eq (Arith.computesIn_iter_done hstep) (by norm_num)
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      have ha1_c : Arith.ComputesIn (binP .intEq (eA (.comp .snd .snd)) (.constInt 1))
          (μ, acc, args) (decide ((a : ℤ) = 1)) 1 :=
        computesIn_binP (proj_euclid_fst hargs).1
          (Arith.computesIn_constInt 1) Arith.computesIn_intEq
      rcases eq_or_ne a 1 with rfl | ha1
      · rw [euclidTerms_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        obtain ⟨tm₁, tm₂, tω, tθ, h1, h2, h3, h4, hbase⟩ :=
          euclidBaseTermProg_computesIn 1 α γ β m₁ m₂ c r₁ r₂
        have hev := Arith.computesIn_comp
          (Arith.computesIn_pair Arith.computesIn_fst (Arith.computesIn_comp hargs hbase))
          (evalSimpleToddProg_computesIn μ tm₁ tm₂ tω tθ)
        rw [h1, h2, h3, h4] at hev
        have hstep : Arith.ComputesIn toddLoopStep (μ, acc, args)
            (.inr (acc + evalSimpleTodd ℚ (toFin3 μ)
              ⟨toFin3 m₁ - r₁ • toFin3 α, toFin3 m₂ - r₂ • toFin3 α,
                toFin3 γ - toFin3 α, toFin3 β - (c : ℤ) • toFin3 α⟩)) 52 := by
          dsimp only [toddLoopStep]
          apply Arith.computesIn_of_eq
          · exact Arith.computesIn_cond_false (by simpa using ha_c)
              (Arith.computesIn_cond_true (by simpa using ha1_c)
                (Arith.computesIn_comp
                  (computesIn_binP
                    (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst)
                    hev Arith.computesIn_ratAdd)
                  Arith.computesIn_inr))
          · norm_num
        exact Arith.computesIn_of_eq (Arith.computesIn_iter_done hstep) (by norm_num)
      · rw [euclidTerms_step ha0 ha1, List.map_cons, List.sum_cons, ← add_assoc]
        obtain ⟨β₂, m₁', m₂', tm₁, tm₂, tω, tθ, hβ₂, hm₁', hm₂', htm1, htm2, htω, htθ, hadv⟩ :=
          euclidAdvanceProg_computesIn a α γ β m₁ m₂ c r₁ r₂
        let c₁ := sremExp a (c : ℤ)
        let c₂ := c₁.natAbs
        have hc2_le : c₂ ≤ a / 2 := sremExp_natAbs_le_half ha_pos (c : ℤ)
        have hc2_lt : c₂ < a := hc2_le.trans_lt (Nat.div_lt_self ha_pos Nat.one_lt_two)
        let termVal := evalSimpleTodd ℚ (toFin3 μ)
          ⟨toFin3 tm₁, toFin3 tm₂, toFin3 tω, toFin3 tθ⟩
        have hstep : Arith.ComputesIn toddLoopStep (μ, acc, args)
            (.inl (μ, acc + termVal,
              ((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ),
                if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁),
                if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)))))) 100 := by
          have hμ' := Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
            (x := ((((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ),
              if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁),
              if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)))), (tm₁, tm₂, tω, tθ)),
              (μ, acc, args)))
          have hacc' := Arith.computesIn_comp
            (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
            Arith.computesIn_fst
            (x := ((((c₂ : ℤ), (β₂, γ, α, m₂', m₁', ((a : ℤ),
              if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁),
              if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)))), (tm₁, tm₂, tω, tθ)),
              (μ, acc, args)))
          have heval := Arith.computesIn_comp
            (Arith.computesIn_pair hμ'
              (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd))
            (evalSimpleToddProg_computesIn μ tm₁ tm₂ tω tθ)
          have hbody := Arith.computesIn_comp (Arith.computesIn_pair hμ'
            (Arith.computesIn_pair
              (computesIn_binP hacc' heval Arith.computesIn_ratAdd)
              (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst)))
            (Arith.computesIn_inl (β := ℚ))
          dsimp only [toddLoopStep]
          apply Arith.computesIn_of_eq
          · exact Arith.computesIn_cond_false (by simpa [ha0] using ha_c)
              (Arith.computesIn_cond_false (by simpa [ha1] using ha1_c)
                (computesIn_letP (Arith.computesIn_comp hargs hadv) hbody))
          · norm_num
        have hih := ih c₂ hc2_lt μ (acc + termVal) β₂ γ α m₂' m₁' a
          (if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁))
          (if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁))
        have htv : termVal = evalSimpleTodd ℚ (toFin3 μ)
            ⟨(if 0 ≤ c₁ then toFin3 m₂ - remQuo a r₂ • toFin3 α
                else (toFin3 m₁ - (toFin3 β - sremQuo a (c : ℤ) • toFin3 α)) -
                  remQuo a (r₁ - c₁) • toFin3 α) -
                (if 0 ≤ c₁ then remExp a r₂ else remExp a (r₁ - c₁)) • toFin3 γ,
              (if 0 ≤ c₁ then toFin3 m₁ - remQuo a r₁ • toFin3 α
                else (toFin3 m₂ - (toFin3 β - sremQuo a (c : ℤ) • toFin3 α)) -
                  remQuo a (r₂ - c₁) • toFin3 α) -
                (if 0 ≤ c₁ then remExp a r₁ else remExp a (r₂ - c₁)) • toFin3 γ,
              toFin3 α - (a : ℤ) • toFin3 γ,
              (if 0 ≤ c₁ then toFin3 β - sremQuo a (c : ℤ) • toFin3 α
                else -(toFin3 β - sremQuo a (c : ℤ) • toFin3 α)) - (c₂ : ℤ) • toFin3 γ⟩ := by
          dsimp [termVal]
          rw [htm1, htm2, htω, htθ, hβ₂, hm₁', hm₂']
        dsimp only [c₁, c₂] at hstep hih htv
        rw [htv] at hstep hih
        rw [hβ₂, hm₁', hm₂'] at hih
        have hbound : 100 + 105 * (Nat.log 2 c₂ + 2) + 1 ≤ 105 * (Nat.log 2 a + 2) := by
          rcases eq_or_ne c₂ 0 with hc20 | hc20
          · rw [hc20, Nat.log_zero_right]
            have ha_ge2 : 2 ≤ a := by omega
            have hlog1 : 1 ≤ Nat.log 2 a := Nat.log_pos Nat.one_lt_two ha_ge2
            omega
          · have hc2_pos : 0 < c₂ := Nat.pos_of_ne_zero hc20
            have hlog : Nat.log 2 c₂ + 1 ≤ Nat.log 2 a := by
              rw [← Nat.log_mul_base Nat.one_lt_two hc2_pos.ne', mul_comm]
              exact Nat.log_mono_right (by omega)
            omega
        exact Arith.computesIn_of_eq (Arith.computesIn_iter_step hstep hih) hbound

end EuclidLoopPrograms

end Papers.arxiv_2406_18955
