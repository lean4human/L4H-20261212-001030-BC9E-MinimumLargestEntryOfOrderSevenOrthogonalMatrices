import Mathlib
import Target

private def bc9eDenom : Int := 7877001673848165

private def bc9eIntMat : Fin 7 → Fin 7 → Int :=
  ![
  ![785203385347151, 3501051018649444, -3506086559821056, -614955420130144, -3499509948303010, -3493192898830600, 3471811218635354],
  ![3475671325612244, -2895567037473569, -3479150951435904, 3478925251392104, -2896156672081090, 2898235504970600, -766583966997214],
  ![620913526040944, 3495986668278896, 794891292832731, -3503347466261696, -3489589101074840, 3500294111014600, -3479240202037664],
  ![3507386022613856, 3492414960297304, 614041266842304, 789323695330331, 3498563042102840, 3489883843705400, 3482689367105864],
  ![3495358003906090, -627153455166190, -3498057151549440, -3497464477719560, 3494132323780060, -2093241837392000, -2894308664206415],
  ![3497730040589400, 2089141034658600, 3493444449444600, 3497180121875400, -621133893561000, -3498404101188165, -2896457866970400],
  ![3494479434623054, -3496966100408114, 3492930612008136, -3493860665962936, -2097836637722815, -627015907227400, 2899190028860636]
  ]

private def bc9eMaxNum : Int := 3507386022613856

private lemma bc9e_orth_int :
    ∀ i j : Fin 7,
      (Finset.univ.sum fun k : Fin 7 => bc9eIntMat i k * bc9eIntMat j k) =
        if i = j then bc9eDenom * bc9eDenom else 0 := by
  decide

private lemma bc9e_bound_int :
    ∀ i j : Fin 7, |bc9eIntMat i j| ≤ bc9eMaxNum := by
  decide

private lemma bc9e_attained_int :
    |bc9eIntMat 3 0| = bc9eMaxNum := by
  decide

private lemma bc9e_denom_pos : (0 : ℝ) < (bc9eDenom : ℝ) := by
  norm_num [bc9eDenom]

private lemma bc9e_max_lt_target :
    (bc9eMaxNum : ℝ) / (bc9eDenom : ℝ) < (1 : ℝ) / 7 + 3 * Real.sqrt 2 / 14 := by
  have hd : (0 : ℝ) < (bc9eDenom : ℝ) := bc9e_denom_pos
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_lt_iff₀ hd]
  have hgoal : (14 * (bc9eMaxNum : ℝ) - 2 * (bc9eDenom : ℝ)) ^ 2 <
      (3 * (bc9eDenom : ℝ) * Real.sqrt 2) ^ 2 := by
    have hmul : (3 * (bc9eDenom : ℝ) * Real.sqrt 2) ^ 2 =
        18 * (bc9eDenom : ℝ) ^ 2 := by
      calc
        (3 * (bc9eDenom : ℝ) * Real.sqrt 2) ^ 2 =
            9 * (bc9eDenom : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
        _ = 9 * (bc9eDenom : ℝ) ^ 2 * 2 := by rw [hsq2]
        _ = 18 * (bc9eDenom : ℝ) ^ 2 := by ring
    rw [hmul]
    norm_num [bc9eMaxNum, bc9eDenom]
  have hpos : 0 < 3 * (bc9eDenom : ℝ) * Real.sqrt 2 := by
    have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hlt : 14 * (bc9eMaxNum : ℝ) - 2 * (bc9eDenom : ℝ) <
      3 * (bc9eDenom : ℝ) * Real.sqrt 2 := by
    nlinarith
  linarith

private noncomputable def bc9eMat : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j => (bc9eIntMat i j : ℝ) / (bc9eDenom : ℝ)

private lemma bc9eMat_orth : bc9eMat * bc9eMat.transpose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bc9eMat, Matrix.of_apply, Matrix.one_apply]
  have hd : (bc9eDenom : ℝ) ≠ 0 := ne_of_gt bc9e_denom_pos
  have hint := bc9e_orth_int i j
  have hcast :
      (Finset.univ.sum fun k : Fin 7 =>
        ((bc9eIntMat i k : ℝ) * (bc9eIntMat j k : ℝ))) =
      if i = j then (bc9eDenom : ℝ) * (bc9eDenom : ℝ) else 0 := by
    have h1 :
        (Finset.univ.sum fun k : Fin 7 =>
          ((bc9eIntMat i k : ℝ) * (bc9eIntMat j k : ℝ))) =
        (((Finset.univ.sum fun k : Fin 7 =>
          bc9eIntMat i k * bc9eIntMat j k) : ℤ) : ℝ) := by
      push_cast
      rfl
    rw [h1, hint]
    split_ifs <;> push_cast <;> rfl
  have hsum :
      (Finset.univ.sum fun k : Fin 7 =>
        ((bc9eIntMat i k : ℝ) / (bc9eDenom : ℝ)) *
          ((bc9eIntMat j k : ℝ) / (bc9eDenom : ℝ))) =
      (Finset.univ.sum fun k : Fin 7 =>
        ((bc9eIntMat i k : ℝ) * (bc9eIntMat j k : ℝ))) /
        ((bc9eDenom : ℝ) * (bc9eDenom : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum, hcast]
  split_ifs
  · exact div_self (mul_ne_zero hd hd)
  · simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hlb := h.2
  set r : ℝ := (bc9eMaxNum : ℝ) / (bc9eDenom : ℝ)
  have hr_mem :
      r ∈ {r : ℝ | ∃ M : Matrix (Fin 7) (Fin 7) ℝ,
        M * M.transpose = 1 ∧
        (∀ i j : Fin 7, |M i j| ≤ r) ∧
        (∃ i j : Fin 7, |M i j| = r)} := by
    refine ⟨bc9eMat, bc9eMat_orth, ?_, ?_⟩
    · intro i j
      simp only [bc9eMat, Matrix.of_apply, abs_div, abs_of_pos bc9e_denom_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt bc9e_denom_pos)
      have hb := bc9e_bound_int i j
      exact_mod_cast hb
    · refine ⟨3, 0, ?_⟩
      simp only [bc9eMat, Matrix.of_apply, abs_div, abs_of_pos bc9e_denom_pos]
      congr 1
      have ha := bc9e_attained_int
      exact_mod_cast ha
  have hle : (1 : ℝ) / 7 + 3 * Real.sqrt 2 / 14 ≤ r := hlb hr_mem
  linarith [bc9e_max_lt_target]
