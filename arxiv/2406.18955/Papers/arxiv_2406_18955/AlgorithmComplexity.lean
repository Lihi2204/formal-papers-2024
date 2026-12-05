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

public import Papers.arxiv_2406_18955.EuclidLoopPrograms

/-!
# Full O(log b) Operation Complexity Proof of Algorithm 1 (Theorem 4.1)

This module assembles the `O(log b + 1)` arithmetic program `algorithm1Prog` in the `Arith`
model and proves Theorem 4.1 (`theorem_4_1`) combining exact equality with
`Nat.denumerant ![a, b, c] n` and an explicit `O(log b + 1)` ring-operation bound.

## Main declarations

- `Papers.arxiv_2406_18955.algorithm1Prog`: full `Arith (ℤ × ℤ × ℤ × ℤ) ℤ` realization of
  Algorithm 1.
- `Papers.arxiv_2406_18955.algorithm1Prog_computesIn`: proves `algorithm1Prog` computes
  `(Nat.denumerant ![a, b, c] n : ℤ)` in at most `950 * (Nat.log 2 b + 1)` operations.
- `Papers.arxiv_2406_18955.theorem_4_1`: full Theorem 4.1 combining correctness of `algorithm1`
  with the `O(log b + 1)` operation bound `algorithm1Prog_computesIn`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 4 (`\label{TheAlgorithmBEG}`, Theorem 4.1): `algorithm1Prog`,
    `algorithm1Prog_computesIn`, `theorem_4_1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_18955

section Algorithm1Program

private lemma toFin3_one_q_sq (vs : List (Fin 3 → ℚ)) :
    toFin3 (1, cauchyBound vs, cauchyBound vs * cauchyBound vs) = goodExpVec vs := by
  rw [goodExpVec_def, toFin3_def]

private def branchArgsProg :
    Arith (ℤ × ℤ × ℤ × Q3 × Q3 × Q3 × ℤ × ℤ) EuclidArgs :=
  let a₁ := .fst
  let s₁ := .snd
  let s₂ := .comp .snd s₁
  let s₃ := .comp .snd s₂
  let s₄ := .comp .snd s₃
  let s₅ := .comp .snd s₄
  let s₆ := .comp .snd s₅
  let c := .comp .fst s₁
  let n₁ := .comp .fst s₂
  let α₀ := .comp .fst s₃
  let β₀ := .comp .fst s₄
  let δ₀ := .comp .fst s₅
  let u := .comp .fst s₆
  let v := .comp .snd s₆
  let s := binP .intAdd (binP .intEDiv n₁ c) (.constInt 1)
  let ck := binP .intMul c (.comp .intAbs v)
  let α := binP q3SmulProg (binP .ratDiv (.const 1) (.comp .intCast v)) α₀
  let γ := binP q3AddProg
    (binP q3SmulProg (binP .ratDiv (.comp .intCast u) (.comp .intCast v)) α₀) β₀
  let m₂ := binP q3ZSmulProg s δ₀
  let r₁ := binP .intSub (.constInt 0) n₁
  let r₂ := binP .intSub (binP .intMul s c) n₁
  letP (.pair s (.pair ck (.pair α (.pair γ (.pair m₂ (.pair r₁ r₂))))))
    (let p₀ := .fst
     let p₁ := .comp .snd p₀
     let p₂ := .comp .snd p₁
     let p₃ := .comp .snd p₂
     let p₄ := .comp .snd p₃
     let p₅ := .comp .snd p₄
     let ck' := .comp .fst p₁
     let α' := .comp .fst p₂
     let γ' := .comp .fst p₃
     let m₂' := .comp .fst p₄
     let r₁' := .comp .fst p₅
     let r₂' := .comp .snd p₅
     let a₁' := .comp a₁ .snd
     let δ₀' := .comp δ₀ .snd
     let v' := .comp v .snd
     .cond (binP .intLe (.constInt 0) v')
       (.pair a₁' (.pair α' (.pair γ' (.pair δ₀'
         (.pair (.pair (.const 0) (.pair (.const 0) (.const 0)))
           (.pair m₂' (.pair ck'
             (.pair (binP .intMul r₁' v') (binP .intMul r₂' v')))))))))
       (.pair a₁' (.pair α' (.pair γ' (.pair (.comp q3NegProg δ₀')
         (.pair (binP q3SubProg m₂' δ₀')
           (.pair (binP q3SubProg (.pair (.const 0) (.pair (.const 0) (.const 0))) δ₀')
             (.pair ck'
               (.pair (binP .intAdd (binP .intMul r₂' v') ck')
                 (binP .intAdd (binP .intMul r₁' v') ck'))))))))))

private lemma branchArgsProg_computesIn (a₁ c n₁ : ℕ) (α₀ β₀ δ₀ : Q3) (u v : ℤ) :
    let args := branchArgs c n₁ (toFin3 α₀) (toFin3 β₀) (toFin3 δ₀) u v
    ∃ α γ β m₁ m₂ : Q3,
      toFin3 α = args.1 ∧
      toFin3 γ = args.2.1 ∧
      toFin3 β = args.2.2.1 ∧
      toFin3 m₁ = args.2.2.2.1 ∧
      toFin3 m₂ = args.2.2.2.2.1 ∧
      Arith.ComputesIn branchArgsProg
        ((a₁ : ℤ), (c : ℤ), (n₁ : ℤ), α₀, β₀, δ₀, u, v)
        ((a₁ : ℤ), (α, γ, β, m₁, m₂, ((args.2.2.2.2.2.1 : ℤ),
          args.2.2.2.2.2.2.1, args.2.2.2.2.2.2.2))) 40 := by
  rw [branchArgs_def]
  dsimp only
  let s : ℕ := n₁ / c + 1
  have hs_eq : (n₁ : ℤ) / (c : ℤ) + 1 = (s : ℤ) := by
    simp [s]
  have hck_eq : (c : ℤ) * |v| = ((c * v.natAbs : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs, Nat.cast_mul]
  let inp : ℤ × ℤ × ℤ × Q3 × Q3 × Q3 × ℤ × ℤ := ((a₁ : ℤ), (c : ℤ), (n₁ : ℤ), α₀, β₀, δ₀, u, v)
  have s₁ : Arith.ComputesIn .snd inp ((c : ℤ), (n₁ : ℤ), α₀, β₀, δ₀, u, v) 0 :=
    Arith.computesIn_snd
  have s₂ := Arith.computesIn_comp s₁ Arith.computesIn_snd
  have s₃ := Arith.computesIn_comp s₂ Arith.computesIn_snd
  have s₄ := Arith.computesIn_comp s₃ Arith.computesIn_snd
  have s₅ := Arith.computesIn_comp s₄ Arith.computesIn_snd
  have s₆ := Arith.computesIn_comp s₅ Arith.computesIn_snd
  have hc_c := Arith.computesIn_comp s₁ Arith.computesIn_fst
  have hn_c := Arith.computesIn_comp s₂ Arith.computesIn_fst
  have hα_c := Arith.computesIn_comp s₃ Arith.computesIn_fst
  have hβ_c := Arith.computesIn_comp s₄ Arith.computesIn_fst
  have hδ_c := Arith.computesIn_comp s₅ Arith.computesIn_fst
  have hu_c := Arith.computesIn_comp s₆ Arith.computesIn_fst
  have hv_c := Arith.computesIn_comp s₆ Arith.computesIn_snd
  have hs_c_raw := computesIn_binP (computesIn_binP hn_c hc_c Arith.computesIn_intEDiv)
    (Arith.computesIn_constInt 1) Arith.computesIn_intAdd
  rw [hs_eq] at hs_c_raw
  have hs_c := Arith.computesIn_of_eq hs_c_raw (by norm_num : _ ≤ 2)
  let αQ : Q3 := ((1 / (v : ℚ)) * α₀.1, (1 / (v : ℚ)) * α₀.2.1, (1 / (v : ℚ)) * α₀.2.2)
  let uα : Q3 := (((u : ℚ) / (v : ℚ)) * α₀.1, ((u : ℚ) / (v : ℚ)) * α₀.2.1,
    ((u : ℚ) / (v : ℚ)) * α₀.2.2)
  let γQ : Q3 := (uα.1 + β₀.1, uα.2.1 + β₀.2.1, uα.2.2 + β₀.2.2)
  let m₂Q : Q3 := ((s : ℚ) * δ₀.1, (s : ℚ) * δ₀.2.1, (s : ℚ) * δ₀.2.2)
  let r₁ : ℤ := 0 - (n₁ : ℤ)
  let r₂ : ℤ := (s : ℤ) * (c : ℤ) - (n₁ : ℤ)
  have hαQ : toFin3 αQ = (v : ℚ)⁻¹ • toFin3 α₀ := by
    dsimp only [αQ]; rw [toFin3_smul, one_div]
  have hγQ : toFin3 γQ = ((u : ℚ) / (v : ℚ)) • toFin3 α₀ + toFin3 β₀ := by
    dsimp only [γQ]; rw [toFin3_add uα β₀]; dsimp only [uα]; rw [toFin3_smul]
  have hm₂Q : toFin3 m₂Q = (s : ℚ) • toFin3 δ₀ := by
    dsimp only [m₂Q]; rw [toFin3_smul]
  have hr₁_eq : r₁ = -(n₁ : ℤ) := by omega
  have hpre_raw := Arith.computesIn_pair hs_c (Arith.computesIn_pair
    (computesIn_binP hc_c (Arith.computesIn_comp hv_c Arith.computesIn_intAbs)
      Arith.computesIn_intMul)
    (Arith.computesIn_pair
      (computesIn_binP (computesIn_binP (Arith.computesIn_const 1)
        (Arith.computesIn_comp hv_c Arith.computesIn_intCast) Arith.computesIn_ratDiv)
        hα_c (q3SmulProg_computesIn _ _))
      (Arith.computesIn_pair
        (computesIn_binP
          (computesIn_binP (computesIn_binP (Arith.computesIn_comp hu_c Arith.computesIn_intCast)
            (Arith.computesIn_comp hv_c Arith.computesIn_intCast) Arith.computesIn_ratDiv)
            hα_c (q3SmulProg_computesIn _ _))
          hβ_c (q3AddProg_computesIn _ _))
        (Arith.computesIn_pair
          (computesIn_binP hs_c hδ_c (q3ZSmulProg_computesIn _ _))
          (Arith.computesIn_pair
            (computesIn_binP (Arith.computesIn_constInt 0) hn_c Arith.computesIn_intSub)
            (computesIn_binP (computesIn_binP hs_c hc_c Arith.computesIn_intMul) hn_c
              Arith.computesIn_intSub))))))
  rw [hck_eq] at hpre_raw
  have hpre := Arith.computesIn_of_eq hpre_raw (by norm_num : _ ≤ 25)
  let pre := ((s : ℤ), ((c * v.natAbs : ℕ) : ℤ), αQ, γQ, m₂Q, r₁, r₂)
  let ctx := (pre, inp)
  have p₀ : Arith.ComputesIn .fst ctx pre 0 := Arith.computesIn_fst
  have p₁ := Arith.computesIn_comp p₀ Arith.computesIn_snd
  have p₂ := Arith.computesIn_comp p₁ Arith.computesIn_snd
  have p₃ := Arith.computesIn_comp p₂ Arith.computesIn_snd
  have p₄ := Arith.computesIn_comp p₃ Arith.computesIn_snd
  have p₅ := Arith.computesIn_comp p₄ Arith.computesIn_snd
  have hck' := Arith.computesIn_comp p₁ Arith.computesIn_fst
  have hα' := Arith.computesIn_comp p₂ Arith.computesIn_fst
  have hγ' := Arith.computesIn_comp p₃ Arith.computesIn_fst
  have hm₂' := Arith.computesIn_comp p₄ Arith.computesIn_fst
  have hr₁' := Arith.computesIn_comp p₅ Arith.computesIn_fst
  have hr₂' := Arith.computesIn_comp p₅ Arith.computesIn_snd
  have ha₁' := Arith.computesIn_comp (Arith.computesIn_snd (x := ctx)) Arith.computesIn_fst
  have hδ₀' := Arith.computesIn_comp (Arith.computesIn_snd (x := ctx)) hδ_c
  have hv' := Arith.computesIn_comp (Arith.computesIn_snd (x := ctx)) hv_c
  have hcond := computesIn_binP (Arith.computesIn_constInt 0) hv' Arith.computesIn_intLe
  by_cases hv : 0 ≤ v
  · simp only [hv, ↓reduceIte]
    have hcond' := hcond
    change Arith.ComputesIn _ ctx (decide (0 ≤ v)) 1 at hcond'
    rw [decide_eq_true hv] at hcond'
    refine ⟨αQ, γQ, δ₀, (0, 0, 0), m₂Q, hαQ, hγQ, rfl, toFin3_zero, hm₂Q, ?_⟩
    rw [← hr₁_eq]
    dsimp only [branchArgsProg]
    apply Arith.computesIn_of_eq
    · exact computesIn_letP hpre (Arith.computesIn_cond_true hcond'
        (Arith.computesIn_pair ha₁' (Arith.computesIn_pair hα'
          (Arith.computesIn_pair hγ' (Arith.computesIn_pair hδ₀' (Arith.computesIn_pair
            (Arith.computesIn_pair (Arith.computesIn_const 0)
              (Arith.computesIn_pair (Arith.computesIn_const 0) (Arith.computesIn_const 0)))
            (Arith.computesIn_pair hm₂' (Arith.computesIn_pair hck'
              (Arith.computesIn_pair (computesIn_binP hr₁' hv' Arith.computesIn_intMul)
                (computesIn_binP hr₂' hv' Arith.computesIn_intMul))))))))))
    · norm_num
  · simp only [hv, ↓reduceIte]
    have hcond' := hcond
    change Arith.ComputesIn _ ctx (decide (0 ≤ v)) 1 at hcond'
    rw [decide_eq_false hv] at hcond'
    let nδ : Q3 := (0 - δ₀.1, 0 - δ₀.2.1, 0 - δ₀.2.2)
    let m₂d : Q3 := (m₂Q.1 - δ₀.1, m₂Q.2.1 - δ₀.2.1, m₂Q.2.2 - δ₀.2.2)
    let zQ : Q3 := (0, 0, 0)
    let m₁d : Q3 := (zQ.1 - δ₀.1, zQ.2.1 - δ₀.2.1, zQ.2.2 - δ₀.2.2)
    refine ⟨αQ, γQ, nδ, m₂d, m₁d, hαQ, hγQ, by dsimp only [nδ]; exact toFin3_neg δ₀,
      by dsimp only [m₂d]; rw [toFin3_sub m₂Q δ₀, hm₂Q],
      by dsimp only [m₁d]; rw [toFin3_sub zQ δ₀]; dsimp only [zQ]; rw [toFin3_zero],
      ?_⟩
    rw [← hr₁_eq]
    dsimp only [branchArgsProg]
    apply Arith.computesIn_of_eq
    · exact computesIn_letP hpre (Arith.computesIn_cond_false hcond'
        (Arith.computesIn_pair ha₁' (Arith.computesIn_pair hα'
          (Arith.computesIn_pair hγ' (Arith.computesIn_pair
            (Arith.computesIn_comp hδ₀' (q3NegProg_computesIn δ₀))
            (Arith.computesIn_pair (computesIn_binP hm₂' hδ₀' (q3SubProg_computesIn _ _))
              (Arith.computesIn_pair (computesIn_binP
                (Arith.computesIn_pair (Arith.computesIn_const 0)
                  (Arith.computesIn_pair (Arith.computesIn_const 0) (Arith.computesIn_const 0)))
                hδ₀' (q3SubProg_computesIn _ _))
                (Arith.computesIn_pair hck' (Arith.computesIn_pair
                  (computesIn_binP (computesIn_binP hr₂' hv' Arith.computesIn_intMul) hck'
                    Arith.computesIn_intAdd)
                  (computesIn_binP (computesIn_binP hr₁' hv' Arith.computesIn_intMul) hck'
                    Arith.computesIn_intAdd))))))))))
    · norm_num

private def adjustBezoutProg : Arith (ℤ × ℤ × ℤ × ℤ) (ℤ × ℤ) :=
  let a' := .fst
  let b' := .comp .fst .snd
  let u₀ := .comp .fst (.comp .snd .snd)
  let v₀ := .comp .snd (.comp .snd .snd)
  .cond (binP .intEq u₀ (.constInt 0))
    (.cond (binP .intEq (binP .intAdd u₀ b') (.constInt 0))
      (.pair (binP .intAdd u₀ (binP .intMul (.constInt 2) b'))
        (binP .intSub v₀ (binP .intMul (.constInt 2) a')))
      (.cond (binP .intEq (binP .intSub v₀ a') (.constInt 0))
        (.pair (binP .intAdd u₀ (binP .intMul (.constInt 2) b'))
          (binP .intSub v₀ (binP .intMul (.constInt 2) a')))
        (.pair (binP .intAdd u₀ b') (binP .intSub v₀ a'))))
    (.cond (binP .intEq v₀ (.constInt 0))
      (.cond (binP .intEq (binP .intAdd u₀ b') (.constInt 0))
        (.pair (binP .intAdd u₀ (binP .intMul (.constInt 2) b'))
          (binP .intSub v₀ (binP .intMul (.constInt 2) a')))
        (.cond (binP .intEq (binP .intSub v₀ a') (.constInt 0))
          (.pair (binP .intAdd u₀ (binP .intMul (.constInt 2) b'))
            (binP .intSub v₀ (binP .intMul (.constInt 2) a')))
          (.pair (binP .intAdd u₀ b') (binP .intSub v₀ a'))))
      (.pair u₀ v₀))

private lemma adjustBezoutProg_computesIn (a' b' : ℕ) (u₀ v₀ : ℤ) :
    Arith.ComputesIn adjustBezoutProg ((a' : ℤ), (b' : ℤ), u₀, v₀)
      (adjustNonzeroBezout a' b' u₀ v₀) 12 := by
  rw [adjustNonzeroBezout_def]
  let inp : ℤ × ℤ × ℤ × ℤ := ((a' : ℤ), (b' : ℤ), u₀, v₀)
  have ha : Arith.ComputesIn .fst inp (a' : ℤ) 0 := Arith.computesIn_fst
  have hb : Arith.ComputesIn (.comp .fst .snd) inp (b' : ℤ) 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
  have hu : Arith.ComputesIn (.comp .fst (.comp .snd .snd)) inp u₀ 0 :=
    Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
      Arith.computesIn_fst
  have hv : Arith.ComputesIn (.comp .snd (.comp .snd .snd)) inp v₀ 0 :=
    Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
      Arith.computesIn_snd
  have h1 := Arith.computesIn_pair (computesIn_binP hu hb Arith.computesIn_intAdd)
    (computesIn_binP hv ha Arith.computesIn_intSub)
  have h2 := Arith.computesIn_pair
    (computesIn_binP hu (computesIn_binP (Arith.computesIn_constInt 2) hb Arith.computesIn_intMul)
      Arith.computesIn_intAdd)
    (computesIn_binP hv (computesIn_binP (Arith.computesIn_constInt 2) ha Arith.computesIn_intMul)
      Arith.computesIn_intSub)
  have hsub : Arith.ComputesIn
      (.cond (binP .intEq (binP .intAdd (.comp .fst (.comp .snd .snd)) (.comp .fst .snd))
          (.constInt 0))
        (.pair (binP .intAdd (.comp .fst (.comp .snd .snd))
            (binP .intMul (.constInt 2) (.comp .fst .snd)))
          (binP .intSub (.comp .snd (.comp .snd .snd)) (binP .intMul (.constInt 2) .fst)))
        (.cond (binP .intEq (binP .intSub (.comp .snd (.comp .snd .snd)) .fst) (.constInt 0))
          (.pair (binP .intAdd (.comp .fst (.comp .snd .snd))
              (binP .intMul (.constInt 2) (.comp .fst .snd)))
            (binP .intSub (.comp .snd (.comp .snd .snd)) (binP .intMul (.constInt 2) .fst)))
          (.pair (binP .intAdd (.comp .fst (.comp .snd .snd)) (.comp .fst .snd))
            (binP .intSub (.comp .snd (.comp .snd .snd)) .fst))))
      inp
      (if u₀ + (b' : ℤ) ≠ 0 ∧ v₀ - (a' : ℤ) ≠ 0 then (u₀ + (b' : ℤ), v₀ - (a' : ℤ))
        else (u₀ + 2 * (b' : ℤ), v₀ - 2 * (a' : ℤ))) 9 := by
    have cu := computesIn_binP (computesIn_binP hu hb Arith.computesIn_intAdd)
      (Arith.computesIn_constInt 0) Arith.computesIn_intEq
    have cv := computesIn_binP (computesIn_binP hv ha Arith.computesIn_intSub)
      (Arith.computesIn_constInt 0) Arith.computesIn_intEq
    by_cases h1u : u₀ + (b' : ℤ) = 0
    · rw [ite_eq_right (not_and.mpr fun h ↦ absurd h1u h)]
      apply Arith.computesIn_of_eq
      · exact Arith.computesIn_cond_true (by simpa [inp, h1u] using cu) h2
      · norm_num
    · by_cases h1v : v₀ - (a' : ℤ) = 0
      · rw [ite_eq_right (not_and.mpr fun _ ↦ not_not.mpr h1v)]
        apply Arith.computesIn_of_eq
        · exact Arith.computesIn_cond_false (by simpa [inp, h1u] using cu)
            (Arith.computesIn_cond_true (by simpa [inp, h1v] using cv) h2)
        · norm_num
      · rw [ite_eq_left ⟨h1u, h1v⟩]
        apply Arith.computesIn_of_eq
        · exact Arith.computesIn_cond_false (by simpa [inp, h1u] using cu)
            (Arith.computesIn_cond_false (by simpa [inp, h1v] using cv) h1)
        · norm_num
  have cu0 := computesIn_binP hu (Arith.computesIn_constInt 0) Arith.computesIn_intEq
  have cv0 := computesIn_binP hv (Arith.computesIn_constInt 0) Arith.computesIn_intEq
  dsimp only [adjustBezoutProg]
  by_cases hu0 : u₀ = 0
  · rw [ite_eq_right (not_and.mpr fun h ↦ absurd hu0 h)]
    apply Arith.computesIn_of_eq
    · exact Arith.computesIn_cond_true (by simpa [inp, hu0] using cu0) hsub
    · norm_num
  · by_cases hv0 : v₀ = 0
    · rw [ite_eq_right (not_and.mpr fun _ ↦ not_not.mpr hv0)]
      apply Arith.computesIn_of_eq
      · exact Arith.computesIn_cond_false (by simpa [inp, hu0] using cu0)
          (Arith.computesIn_cond_true (by simpa [inp, hv0] using cv0) hsub)
      · norm_num
    · rw [ite_eq_left ⟨hu0, hv0⟩]
      apply Arith.computesIn_of_eq
      · exact Arith.computesIn_cond_false (by simpa [inp, hu0] using cu0)
          (Arith.computesIn_cond_false (by simpa [inp, hv0] using cv0)
            (Arith.computesIn_pair hu hv))
      · norm_num

private def algoRatFromProg : Arith (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) ℚ :=
  let a' := .fst
  let s₁ := .snd
  let s₂ := .comp .snd s₁
  let s₃ := .comp .snd s₂
  let s₄ := .comp .snd s₃
  let b' := .comp .fst s₁
  let c := .comp .fst s₂
  let n₁ := .comp .fst s₃
  let u := .comp .fst s₄
  let v := .comp .snd s₄
  let e₀ : Arith _ Q3 := .pair (.const 1) (.pair (.const 0) (.const 0))
  let e₁ : Arith _ Q3 := .pair (.const 0) (.pair (.const 1) (.const 0))
  let e₂ : Arith _ Q3 := .pair (.const 0) (.pair (.const 0) (.const 1))
  let argsA := .comp branchArgsProg (.pair a' (.pair c (.pair n₁ (.pair e₀ (.pair e₁
    (.pair e₂ (.pair u v)))))))
  let argsB := .comp branchArgsProg (.pair b' (.pair c (.pair n₁ (.pair e₁ (.pair e₀
    (.pair e₂ (.pair v u)))))))
  letP (.pair argsA argsB)
    (let pA := .comp .fst .fst
     let pB := .comp .snd .fst
     let qProg : Arith _ ℚ :=
       .comp cauchyLoopProg (.pair (.comp cauchyLoopProg (.pair (.const 1) pA)) pB)
     letP qProg
       (let q := .fst
        let fstSnd := .comp .fst .snd
        let pA' := .comp .fst fstSnd
        let pB' := .comp .snd fstSnd
        let μ : Arith _ Q3 := .pair (.const 1) (.pair q (binP .ratMul q q))
        .comp toddLoopProg (.pair μ (.pair (.comp toddLoopProg
          (.pair μ (.pair (.const 0) pA'))) pB'))))

private lemma algoRatFromProg_computesIn {a' b' : ℕ} (hab' : a' ≤ b') (c n₁ : ℕ) (u v : ℤ) :
    Arith.ComputesIn algoRatFromProg ((a' : ℤ), (b' : ℤ), (c : ℤ), (n₁ : ℤ), u, v)
      (algoRatFrom a' b' c n₁ u v) (400 * Nat.log 2 b' + 882) := by
  let inp : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := ((a' : ℤ), (b' : ℤ), (c : ℤ), (n₁ : ℤ), u, v)
  obtain ⟨αA, γA, βA, m₁A, m₂A, hαA, hγA, hβA, hm1A, hm2A, hbA⟩ :=
    branchArgsProg_computesIn a' c n₁ (1, 0, 0) (0, 1, 0) (0, 0, 1) u v
  obtain ⟨αB, γB, βB, m₁B, m₂B, hαB, hγB, hβB, hm1B, hm2B, hbB⟩ :=
    branchArgsProg_computesIn b' c n₁ (0, 1, 0) (1, 0, 0) (0, 0, 1) v u
  rw [toFin3_basisVec0, toFin3_basisVec1, toFin3_basisVec2] at hbA hαA hγA hβA hm1A hm2A
  rw [toFin3_basisVec0, toFin3_basisVec1, toFin3_basisVec2] at hbB hαB hγB hβB hm1B hm2B
  let bArgsA := branchArgs c n₁ (basisVec 0) (basisVec 1) (basisVec 2) u v
  let bArgsB := branchArgs c n₁ (basisVec 1) (basisVec 0) (basisVec 2) v u
  let argsA : EuclidArgs := ((a' : ℤ), (αA, γA, βA, m₁A, m₂A,
    ((bArgsA.2.2.2.2.2.1 : ℤ), bArgsA.2.2.2.2.2.2.1, bArgsA.2.2.2.2.2.2.2)))
  let argsB : EuclidArgs := ((b' : ℤ), (αB, γB, βB, m₁B, m₂B,
    ((bArgsB.2.2.2.2.2.1 : ℤ), bArgsB.2.2.2.2.2.2.1, bArgsB.2.2.2.2.2.2.2)))
  have ha' : Arith.ComputesIn .fst inp (a' : ℤ) 0 := Arith.computesIn_fst
  have s₁ : Arith.ComputesIn .snd inp ((b' : ℤ), (c : ℤ), (n₁ : ℤ), u, v) 0 := Arith.computesIn_snd
  have s₂ := Arith.computesIn_comp s₁ Arith.computesIn_snd
  have s₃ := Arith.computesIn_comp s₂ Arith.computesIn_snd
  have s₄ := Arith.computesIn_comp s₃ Arith.computesIn_snd
  have hb' := Arith.computesIn_comp s₁ Arith.computesIn_fst
  have hc := Arith.computesIn_comp s₂ Arith.computesIn_fst
  have hn := Arith.computesIn_comp s₃ Arith.computesIn_fst
  have hu := Arith.computesIn_comp s₄ Arith.computesIn_fst
  have hv := Arith.computesIn_comp s₄ Arith.computesIn_snd
  have he₀ : Arith.ComputesIn (.pair (.const 1) (.pair (.const 0) (.const 0))) inp (1, 0, 0) 0 :=
    Arith.computesIn_pair (Arith.computesIn_const 1)
      (Arith.computesIn_pair (Arith.computesIn_const 0) (Arith.computesIn_const 0))
  have he₁ : Arith.ComputesIn (.pair (.const 0) (.pair (.const 1) (.const 0))) inp (0, 1, 0) 0 :=
    Arith.computesIn_pair (Arith.computesIn_const 0)
      (Arith.computesIn_pair (Arith.computesIn_const 1) (Arith.computesIn_const 0))
  have he₂ : Arith.ComputesIn (.pair (.const 0) (.pair (.const 0) (.const 1))) inp (0, 0, 1) 0 :=
    Arith.computesIn_pair (Arith.computesIn_const 0)
      (Arith.computesIn_pair (Arith.computesIn_const 0) (Arith.computesIn_const 1))
  have hpairAB := Arith.computesIn_of_eq
    (Arith.computesIn_pair
      (Arith.computesIn_comp (Arith.computesIn_pair ha' (Arith.computesIn_pair hc
        (Arith.computesIn_pair hn (Arith.computesIn_pair he₀ (Arith.computesIn_pair he₁
          (Arith.computesIn_pair he₂ (Arith.computesIn_pair hu hv))))))) hbA)
      (Arith.computesIn_comp (Arith.computesIn_pair hb' (Arith.computesIn_pair hc
        (Arith.computesIn_pair hn (Arith.computesIn_pair he₁ (Arith.computesIn_pair he₀
          (Arith.computesIn_pair he₂ (Arith.computesIn_pair hv hu))))))) hbB))
    (by norm_num : _ ≤ 80)
  let tsA := branchTerms a' c n₁ (basisVec 0) (basisVec 1) (basisVec 2) u v
  let tsB := branchTerms b' c n₁ (basisVec 1) (basisVec 0) (basisVec 2) v u
  let ts := algoTermsFrom a' b' c n₁ u v
  let q := cauchyBound (neededVecs ts)
  let ctx₁ := ((argsA, argsB), inp)
  have hpA1 : Arith.ComputesIn (.comp .fst .fst) ctx₁ argsA 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
  have hpB1 : Arith.ComputesIn (.comp .snd .fst) ctx₁ argsB 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd
  have hcA := Arith.computesIn_comp (Arith.computesIn_pair (Arith.computesIn_const 1) hpA1)
    (cauchyLoopProg_computesIn a' 1 αA γA βA m₁A m₂A
      bArgsA.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.2)
  rw [hαA, hγA, hβA, hm1A, hm2A] at hcA
  have htsA_eq : euclidTerms a' bArgsA.1 bArgsA.2.1 bArgsA.2.2.1 bArgsA.2.2.2.1 bArgsA.2.2.2.2.1
      bArgsA.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.2 = tsA := by
    dsimp [tsA, bArgsA]; rw [branchTerms_def]
  rw [htsA_eq] at hcA
  have hcB := Arith.computesIn_comp (Arith.computesIn_pair hcA hpB1)
    (cauchyLoopProg_computesIn b' ((neededVecs tsA).foldl cauchyStep 1) αB γB βB m₁B m₂B
      bArgsB.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.2)
  rw [hαB, hγB, hβB, hm1B, hm2B] at hcB
  have htsB_eq : euclidTerms b' bArgsB.1 bArgsB.2.1 bArgsB.2.2.1 bArgsB.2.2.2.1 bArgsB.2.2.2.2.1
      bArgsB.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.2 = tsB := by
    dsimp [tsB, bArgsB]; rw [branchTerms_def]
  rw [htsB_eq] at hcB
  have hq_eq : (neededVecs tsB).foldl cauchyStep ((neededVecs tsA).foldl cauchyStep 1) = q := by
    dsimp [q, ts]
    rw [cauchyBound_def, algoTermsFrom_def]
    simp only [neededVecs_def, List.flatMap_append, List.foldl_append]
    rfl
  rw [hq_eq] at hcB
  let ctx₂ := (q, ctx₁)
  have hμ : Arith.ComputesIn (.pair (.const 1) (.pair .fst (binP .ratMul .fst .fst)))
      ctx₂ (1, q, q * q) 1 :=
    Arith.computesIn_pair (Arith.computesIn_const 1)
      (Arith.computesIn_pair Arith.computesIn_fst
        (computesIn_binP Arith.computesIn_fst Arith.computesIn_fst Arith.computesIn_ratMul))
  have hfstSnd : Arith.ComputesIn (.comp .fst .snd) ctx₂ (argsA, argsB) 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
  have hpA2 := Arith.computesIn_comp hfstSnd Arith.computesIn_fst
  have hpB2 := Arith.computesIn_comp hfstSnd Arith.computesIn_snd
  have htA := Arith.computesIn_comp
    (Arith.computesIn_pair hμ (Arith.computesIn_pair (Arith.computesIn_const 0) hpA2))
    (toddLoopProg_computesIn a' (1, q, q * q) 0 αA γA βA m₁A m₂A
      bArgsA.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.1 bArgsA.2.2.2.2.2.2.2)
  rw [hαA, hγA, hβA, hm1A, hm2A, htsA_eq, zero_add, toFin3_one_q_sq] at htA
  have htB := Arith.computesIn_comp
    (Arith.computesIn_pair hμ (Arith.computesIn_pair htA hpB2))
    (toddLoopProg_computesIn b' (1, q, q * q)
      ((tsA.map (evalSimpleTodd ℚ (goodExpVec (neededVecs ts)))).sum)
      αB γB βB m₁B m₂B bArgsB.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.1 bArgsB.2.2.2.2.2.2.2)
  rw [hαB, hγB, hβB, hm1B, hm2B, htsB_eq, toFin3_one_q_sq] at htB
  have hsum_eq :
      (tsA.map (evalSimpleTodd ℚ (goodExpVec (neededVecs ts)))).sum +
          (tsB.map (evalSimpleTodd ℚ (goodExpVec (neededVecs ts)))).sum =
        algoRatFrom a' b' c n₁ u v := by
    rw [← List.sum_append, ← List.map_append]
    dsimp [tsA, tsB, ts]
    rw [← algoTermsFrom_def, ← algoRatFrom_def]
  rw [hsum_eq] at htB
  have hlog : Nat.log 2 a' ≤ Nat.log 2 b' := Nat.log_mono_right hab'
  dsimp only [algoRatFromProg]
  exact Arith.computesIn_of_eq (computesIn_letP hpairAB (computesIn_letP hcB htB)) (by omega)

/-- Full `Arith` realization of Algorithm 1 computing the three-variable
denumerant `d(n; a, b, c)` from `(a, b, c, n)` in `O(log b + 1)` arithmetic operations. -/
def algorithm1Prog : Arith (ℤ × ℤ × ℤ × ℤ) ℤ :=
  let a := .fst
  let s₁ := .snd
  let b := .comp .fst s₁
  let gcdAB := .comp extGcdProg (.pair b a)
  letP gcdAB
    (let g₃ := .comp .fst .fst
     let orig := .snd
     let c := .comp .fst (.comp .snd (.comp .snd orig))
     let gcdCG := .comp extGcdProg (.pair c g₃)
     letP gcdCG
       (let uc := .comp .fst (.comp .snd .fst)
        let prev := .snd
        let g₃' := .comp .fst (.comp .fst prev)
        let u₀' := .comp .snd (.comp .snd (.comp .fst prev))
        let v₀' := .comp .fst (.comp .snd (.comp .fst prev))
        let orig' := .comp .snd prev
        let a' := binP .intEDiv (.comp .fst orig') g₃'
        let b' := binP .intEDiv (.comp .fst (.comp .snd orig')) g₃'
        let c' := .comp .fst (.comp .snd (.comp .snd orig'))
        let n' := .comp .snd (.comp .snd (.comp .snd orig'))
        let c₃ := binP .intEMod uc g₃'
        let i := binP .intEMod (binP .intMul n' c₃) g₃'
        let nRed := binP .intEDiv (binP .intSub n' (binP .intMul i c')) g₃'
        letP (.pair a' (.pair b' (.pair c' (.pair nRed (.pair u₀' v₀')))))
          (let p₀ := .fst
           let aR := .comp .fst p₀
           let p₁ := .comp .snd p₀
           let bR := .comp .fst p₁
           let p₂ := .comp .snd p₁
           let p₃ := .comp .snd p₂
           let u₀R := .comp .fst (.comp .snd p₃)
           let v₀R := .comp .snd (.comp .snd p₃)
           let uvProg := .comp adjustBezoutProg (.pair aR (.pair bR (.pair u₀R v₀R)))
           letP uvProg
             (let uR := .comp .fst .fst
              let vR := .comp .snd .fst
              let q₀ := .comp .fst .snd
              let aF := .comp .fst q₀
              let q₁ := .comp .snd q₀
              let bF := .comp .fst q₁
              let q₂ := .comp .snd q₁
              let cF := .comp .fst q₂
              let nF := .comp .fst (.comp .snd q₂)
              .cond (binP .intLe (.constInt 0) nF)
                (.comp .floor (.comp algoRatFromProg
                  (.pair aF (.pair bF (.pair cF (.pair nF (.pair uR vR)))))))
                (.constInt 0)))))

/-- `algorithm1Prog` computes `(Nat.denumerant ![a, b, c] n : ℤ)` for all positive integers
`0 < a < b < c` with `gcd(a, b, c) = 1` and `n : ℕ` in at most `950 * (Nat.log 2 b + 1)`
arithmetic operations. -/
theorem algorithm1Prog_computesIn {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcop_abc : Nat.gcd a (Nat.gcd b c) = 1) (n : ℕ) :
    Arith.ComputesIn algorithm1Prog ((a : ℤ), (b : ℤ), (c : ℤ), (n : ℤ))
      (Nat.denumerant ![a, b, c] n : ℤ) (950 * (Nat.log 2 b + 1)) := by
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  let g₃ := Nat.gcd a b
  have hg₃_ba : Nat.gcd b a = g₃ := Nat.gcd_comm b a
  have hg₃ : 0 < g₃ := Nat.gcd_pos_of_pos_left b ha
  have hg₃_int : (0 : ℤ) < (g₃ : ℤ) := Int.natCast_pos.mpr hg₃
  have hga : g₃ ∣ a := Nat.gcd_dvd_left a b
  have hgb : g₃ ∣ b := Nat.gcd_dvd_right a b
  let a' := a / g₃
  let b' := b / g₃
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hga) hg₃
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hgb) hg₃
  have hab' : a' ≤ b' := Nat.div_le_div_right hab.le
  have hcop_cg3 : Nat.gcd c g₃ = 1 := by
    dsimp [g₃]
    rw [Nat.gcd_comm, Nat.gcd_assoc]
    exact hcop_abc
  obtain ⟨v₀, u₀, hbezBA, hgcdAB⟩ := extGcdProg_computesIn b a
  rw [hg₃_ba] at hbezBA hgcdAB
  obtain ⟨uc, vc, hbezCG, hgcdCG⟩ := extGcdProg_computesIn c g₃
  rw [hcop_cg3] at hbezCG hgcdCG
  have hbez0 : u₀ * (a' : ℤ) + v₀ * (b' : ℤ) = 1 := by
    have hmul : (g₃ : ℤ) * (u₀ * (a' : ℤ) + v₀ * (b' : ℤ)) = (g₃ : ℤ) * 1 := by
      have ha_eq : (g₃ : ℤ) * (a' : ℤ) = (a : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hga
      have hb_eq : (g₃ : ℤ) * (b' : ℤ) = (b : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hgb
      calc
        (g₃ : ℤ) * (u₀ * (a' : ℤ) + v₀ * (b' : ℤ))
            = u₀ * ((g₃ : ℤ) * (a' : ℤ)) + v₀ * ((g₃ : ℤ) * (b' : ℤ)) := by ring
        _ = u₀ * (a : ℤ) + v₀ * (b : ℤ) := by rw [ha_eq, hb_eq]
        _ = v₀ * (b : ℤ) + u₀ * (a : ℤ) := by ring
        _ = (g₃ : ℤ) := hbezBA
        _ = (g₃ : ℤ) * 1 := by ring
    exact mul_left_cancel₀ hg₃_int.ne' hmul
  let c₃_int : ℤ := uc % (g₃ : ℤ)
  let c₃ : ℕ := c₃_int.toNat
  have hc₃_eq : (c₃ : ℤ) = c₃_int := Int.toNat_of_nonneg (Int.emod_nonneg _ hg₃_int.ne')
  have hc₃_mod : (c₃ * c) % g₃ = 1 % g₃ := by
    have hmod1 : (c₃ : ℤ) ≡ uc [ZMOD g₃] := by
      rw [hc₃_eq]
      exact Int.mod_modEq _ _
    have hmod2 : (c₃ : ℤ) * (c : ℤ) ≡ 1 [ZMOD g₃] := by
      have hm := hmod1.mul_right (c : ℤ)
      refine hm.trans (Int.modEq_iff_dvd.mpr ?_)
      refine ⟨vc, ?_⟩
      rw [Nat.cast_one] at hbezCG
      linarith [hbezCG]
    exact Int.natCast_modEq_iff.mp hmod2
  let i_int : ℤ := ((n : ℤ) * c₃_int) % (g₃ : ℤ)
  let i : ℕ := i_int.toNat
  have hi_eq : (i : ℤ) = i_int := Int.toNat_of_nonneg (Int.emod_nonneg _ hg₃_int.ne')
  let nRed : ℤ := ((n : ℤ) - i_int * (c : ℤ)) / (g₃ : ℤ)
  have ha'_cast : (a : ℤ) / (g₃ : ℤ) = (a' : ℤ) := by simp [a']
  have hb'_cast : (b : ℤ) / (g₃ : ℤ) = (b' : ℤ) := by simp [b']
  let inp : ℤ × ℤ × ℤ × ℤ := ((a : ℤ), (b : ℤ), (c : ℤ), (n : ℤ))
  have ha_c : Arith.ComputesIn .fst inp (a : ℤ) 0 := Arith.computesIn_fst
  have hb_c : Arith.ComputesIn (.comp .fst .snd) inp (b : ℤ) 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
  have h1 := Arith.computesIn_comp (Arith.computesIn_pair hb_c ha_c) hgcdAB
  let ctx₁ := (((g₃ : ℤ), v₀, u₀), inp)
  have hg₃_1 : Arith.ComputesIn (.comp .fst .fst) ctx₁ (g₃ : ℤ) 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
  have hc_1 : Arith.ComputesIn (.comp .fst (.comp .snd (.comp .snd .snd))) ctx₁ (c : ℤ) 0 :=
    Arith.computesIn_comp
      (Arith.computesIn_comp
        (Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_snd)
        Arith.computesIn_snd)
      Arith.computesIn_fst
  have h2 := Arith.computesIn_comp (Arith.computesIn_pair hc_1 hg₃_1) hgcdCG
  let ctx₂ := (((1 : ℤ), uc, vc), ctx₁)
  have huc : Arith.ComputesIn (.comp .fst (.comp .snd .fst)) ctx₂ uc 0 :=
    Arith.computesIn_comp (Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd)
      Arith.computesIn_fst
  have hprev : Arith.ComputesIn .snd ctx₂ ctx₁ 0 := Arith.computesIn_snd
  have hfst_prev := Arith.computesIn_comp hprev Arith.computesIn_fst
  have hg₃_2 := Arith.computesIn_comp hfst_prev Arith.computesIn_fst
  have hsnd_fst_prev := Arith.computesIn_comp hfst_prev Arith.computesIn_snd
  have hu₀_2 := Arith.computesIn_comp hsnd_fst_prev Arith.computesIn_snd
  have hv₀_2 := Arith.computesIn_comp hsnd_fst_prev Arith.computesIn_fst
  have horig := Arith.computesIn_comp hprev Arith.computesIn_snd
  have ha_2 := Arith.computesIn_comp horig Arith.computesIn_fst
  have hsnd_orig := Arith.computesIn_comp horig Arith.computesIn_snd
  have hb_2 := Arith.computesIn_comp hsnd_orig Arith.computesIn_fst
  have hsnd2_orig := Arith.computesIn_comp hsnd_orig Arith.computesIn_snd
  have hc_2 := Arith.computesIn_comp hsnd2_orig Arith.computesIn_fst
  have hn_2 := Arith.computesIn_comp hsnd2_orig Arith.computesIn_snd
  have ha'_c := computesIn_binP ha_2 hg₃_2 Arith.computesIn_intEDiv
  have hb'_c := computesIn_binP hb_2 hg₃_2 Arith.computesIn_intEDiv
  rw [ha'_cast] at ha'_c
  rw [hb'_cast] at hb'_c
  have hc₃_c := computesIn_binP huc hg₃_2 Arith.computesIn_intEMod
  have hi_c := computesIn_binP (computesIn_binP hn_2 hc₃_c Arith.computesIn_intMul)
    hg₃_2 Arith.computesIn_intEMod
  have hnRed_c := computesIn_binP
    (computesIn_binP hn_2 (computesIn_binP hi_c hc_2 Arith.computesIn_intMul)
      Arith.computesIn_intSub)
    hg₃_2 Arith.computesIn_intEDiv
  have h3_raw := Arith.computesIn_pair ha'_c (Arith.computesIn_pair hb'_c
    (Arith.computesIn_pair hc_2 (Arith.computesIn_pair hnRed_c
      (Arith.computesIn_pair hu₀_2 hv₀_2))))
  have h3 := Arith.computesIn_of_eq h3_raw (by norm_num : _ ≤ 8)
  let tuple3 := ((a' : ℤ), (b' : ℤ), (c : ℤ), nRed, u₀, v₀)
  let ctx₃ := (tuple3, ctx₂)
  have hp₀ : Arith.ComputesIn .fst ctx₃ tuple3 0 := Arith.computesIn_fst
  have haR := Arith.computesIn_comp hp₀ Arith.computesIn_fst
  have hp₁ := Arith.computesIn_comp hp₀ Arith.computesIn_snd
  have hbR := Arith.computesIn_comp hp₁ Arith.computesIn_fst
  have hp₂ := Arith.computesIn_comp hp₁ Arith.computesIn_snd
  have hp₃ := Arith.computesIn_comp hp₂ Arith.computesIn_snd
  have hu₀R := Arith.computesIn_comp (Arith.computesIn_comp hp₃ Arith.computesIn_snd)
    Arith.computesIn_fst
  have hv₀R := Arith.computesIn_comp (Arith.computesIn_comp hp₃ Arith.computesIn_snd)
    Arith.computesIn_snd
  let uv := adjustNonzeroBezout a' b' u₀ v₀
  have h4 := Arith.computesIn_comp
    (Arith.computesIn_pair haR (Arith.computesIn_pair hbR (Arith.computesIn_pair hu₀R hv₀R)))
    (adjustBezoutProg_computesIn a' b' u₀ v₀)
  let ctx₄ := (uv, ctx₃)
  have huR : Arith.ComputesIn (.comp .fst .fst) ctx₄ uv.1 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_fst
  have hvR : Arith.ComputesIn (.comp .snd .fst) ctx₄ uv.2 0 :=
    Arith.computesIn_comp Arith.computesIn_fst Arith.computesIn_snd
  have hq₀ : Arith.ComputesIn (.comp .fst .snd) ctx₄ tuple3 0 :=
    Arith.computesIn_comp Arith.computesIn_snd Arith.computesIn_fst
  have haF := Arith.computesIn_comp hq₀ Arith.computesIn_fst
  have hq₁ := Arith.computesIn_comp hq₀ Arith.computesIn_snd
  have hbF := Arith.computesIn_comp hq₁ Arith.computesIn_fst
  have hq₂ := Arith.computesIn_comp hq₁ Arith.computesIn_snd
  have hcF := Arith.computesIn_comp hq₂ Arith.computesIn_fst
  have hnF := Arith.computesIn_comp (Arith.computesIn_comp hq₂ Arith.computesIn_snd)
    Arith.computesIn_fst
  have hcond := computesIn_binP (Arith.computesIn_constInt 0) hnF Arith.computesIn_intLe
  have hred := coprime_reduce_step_denumerant ha hb hc hcop_abc n hc₃_mod
  dsimp only at hred
  have hnRed_match : nRed = ((n : ℤ) - ((((n : ℤ) * (c₃ : ℤ)) % (g₃ : ℤ)).toNat : ℤ) * (c : ℤ)) /
      (g₃ : ℤ) := by
    dsimp only [nRed]
    rw [hc₃_eq, ← hi_eq]
  have hlog_a : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab.le
  have hlog_g : Nat.log 2 g₃ ≤ Nat.log 2 b :=
    Nat.log_mono_right ((Nat.le_of_dvd ha hga).trans hab.le)
  have hlog_b' : Nat.log 2 b' ≤ Nat.log 2 b := Nat.log_mono_right (Nat.div_le_self b g₃)
  have h5 : Arith.ComputesIn
      (.cond (binP .intLe (.constInt 0)
          (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd))))))
        (.comp .floor (.comp algoRatFromProg
          (.pair (.comp .fst (.comp .fst .snd))
            (.pair (.comp .fst (.comp .snd (.comp .fst .snd)))
              (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .fst .snd))))
                (.pair (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd)))))
                  (.pair (.comp .fst .fst) (.comp .snd .fst))))))))
        (.constInt 0))
      ctx₄ (Nat.denumerant ![a, b, c] n : ℤ) (400 * Nat.log 2 b' + 884) := by
    by_cases hn_nonneg : 0 ≤ nRed
    · have hn_not_lt : ¬ nRed < 0 := not_lt.mpr hn_nonneg
      have hden_eq : Nat.denumerant ![a, b, c] n = Nat.denumerant ![a', b', c] nRed.toNat := by
        rw [hred, ← hnRed_match, ite_eq_right hn_not_lt]
      obtain ⟨hu_ne, hv_ne, hbez_uv⟩ := adjustNonzeroBezout_spec ha' hb' hbez0
      have hrat_eq := algoRatFrom_eq_denumerant ha' hb' hc nRed.toNat hu_ne hv_ne hbez_uv
      have hfloor_eq : ⌊algoRatFrom a' b' c nRed.toNat uv.1 uv.2⌋ =
          (Nat.denumerant ![a, b, c] n : ℤ) := by
        rw [← hrat_eq, hden_eq, Int.floor_natCast]
      have halgo := algoRatFromProg_computesIn hab' c nRed.toNat uv.1 uv.2
      rw [Int.toNat_of_nonneg hn_nonneg] at halgo
      have hbranch := Arith.computesIn_comp
        (Arith.computesIn_comp
          (Arith.computesIn_pair haF (Arith.computesIn_pair hbF
            (Arith.computesIn_pair hcF (Arith.computesIn_pair hnF
              (Arith.computesIn_pair huR hvR)))))
          halgo)
        Arith.computesIn_floor
      rw [hfloor_eq] at hbranch
      exact Arith.computesIn_of_eq
        (Arith.computesIn_cond_true (by simpa [ctx₄, tuple3, hn_nonneg] using hcond) hbranch)
        (by omega)
    · have hn_lt : nRed < 0 := lt_of_not_ge hn_nonneg
      have hden_zero : (Nat.denumerant ![a, b, c] n : ℤ) = 0 := by
        rw [hred, ← hnRed_match, ite_eq_left hn_lt, Nat.cast_zero]
      rw [hden_zero]
      exact Arith.computesIn_of_eq
        (Arith.computesIn_cond_false (by simpa [ctx₄, tuple3, hn_nonneg] using hcond)
          (Arith.computesIn_constInt 0))
        (by omega)
  dsimp only [algorithm1Prog]
  exact Arith.computesIn_of_eq
    (computesIn_letP h1 (computesIn_letP h2 (computesIn_letP h3 (computesIn_letP h4 h5))))
    (by omega)

/-- Theorem 4.1 of `arXiv:2406.18955`: for all positive integers `0 < a < b < c` with
`gcd(a, b, c) = 1` and `n : ℕ`, Algorithm 1 (`algorithm1` / `algorithm1Prog`) computes
`Nat.denumerant ![a, b, c] n` in `O(log b)` arithmetic operations (at most `1900 * Nat.log 2 b`
operations). -/
theorem theorem_4_1 :
    ∃ C : ℕ, ∀ {a b c : ℕ}, 0 < a → a < b → b < c → Nat.gcd a (Nat.gcd b c) = 1 →
      ∀ n : ℕ,
        algorithm1 a b c n = Nat.denumerant ![a, b, c] n ∧
        Arith.ComputesIn algorithm1Prog ((a : ℤ), (b : ℤ), (c : ℤ), (n : ℤ))
          (Nat.denumerant ![a, b, c] n : ℤ) (C * Nat.log 2 b) := by
  refine ⟨1900, fun {a b c} ha hab hbc hcop n ↦ ?_⟩
  have hb : 0 < b := lt_trans ha hab
  have hc : 0 < c := lt_trans hb hbc
  have hb2 : 2 ≤ b := by omega
  have hlog_pos : 1 ≤ Nat.log 2 b := Nat.log_pos Nat.one_lt_two hb2
  refine ⟨algorithm1_eq_denumerant ha hb hc hcop n,
    Arith.computesIn_of_eq (algorithm1Prog_computesIn ha hab hbc hcop n) (by omega)⟩

end Algorithm1Program

end Papers.arxiv_2406_18955
