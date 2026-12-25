import Target

private lemma rank_one_outer {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.rank = 1) :
    ∃ u v : Fin n → ℂ, Q = Matrix.vecMulVec u v := by
  have hfin : Module.finrank ℂ (LinearMap.range Q.mulVecLin) = 1 := hQ
  have hne : ∃ w : LinearMap.range Q.mulVecLin, w ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (LinearMap.range Q.mulVecLin) :=
      subsingleton_iff_forall_eq 0 |>.mpr h
    have h0 : Module.finrank ℂ (LinearMap.range Q.mulVecLin) = 0 := Module.finrank_zero_of_subsingleton
    omega
  rcases hne with ⟨⟨u, hu⟩, hune⟩
  have hspan : ∀ y ∈ LinearMap.range Q.mulVecLin, ∃ c : ℂ, y = c • u := by
    intro y hy
    have hsub : Submodule.span ℂ ({(⟨u, hu⟩ : LinearMap.range Q.mulVecLin)} : Set _) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hfin, finrank_span_singleton hune]
    have hmem : (⟨y, hy⟩ : LinearMap.range Q.mulVecLin) ∈
        Submodule.span ℂ ({(⟨u, hu⟩ : LinearMap.range Q.mulVecLin)} : Set _) := by
      rw [hsub]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hcol : ∀ j : Fin n, ∃ c : ℂ, (fun i => Q i j) = c • u := by
    intro j
    have hmem : (fun i => Q i j) ∈ LinearMap.range Q.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact hspan _ hmem
  choose v hv using hcol
  refine ⟨u, v, ?_⟩
  ext i j
  have hij := congrFun (hv j) i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] at hij ⊢
  rw [hij, mul_comm]

private lemma det_updateRow_finset_sum {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) (S : Finset (Fin n)) (f : Fin n → Fin n → R) :
    (M.updateRow i (∑ j ∈ S, f j)).det = ∑ j ∈ S, (M.updateRow i (f j)).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i (by simp)
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Matrix.det_updateRow_add, ih, Finset.sum_insert has]

private lemma det_sub_vecMulVec {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    (M - Matrix.vecMulVec u v).det =
      M.det - ∑ i : Fin n, ∑ j : Fin n, (u i * v j) * (M.updateRow i (Pi.single j 1)).det := by
  have hrow : ∀ S : Finset (Fin n),
      (Matrix.of fun i => if i ∈ S then M i - u i • v else M i).det =
        M.det - ∑ i ∈ S, u i * (M.updateRow i v).det := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty, sub_zero]
      rfl
    | @insert a s has ih =>
      let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i => if i ∈ s then M i - u i • v else M i
      have hupd : (Matrix.of fun i => if i ∈ insert a s then M i - u i • v else M i) =
          A.updateRow a (M a - u a • v) := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [A]
        · simp [A, hia]
      rw [hupd, sub_eq_add_neg, Matrix.det_updateRow_add]
      have hA_a : A.updateRow a (M a) = A := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [A, has]
        · simp [A, hia]
      rw [hA_a, ih]
      have hneg : A.updateRow a (-(u a • v)) = A.updateRow a ((-u a) • v) := by
        ext i j; by_cases hia : i = a <;> simp [hia]
      rw [hneg, Matrix.det_updateRow_smul]
      have hAsame : (A.updateRow a v).det = (M.updateRow a v).det := by
        clear ih hupd hA_a hneg
        induction s using Finset.induction_on with
        | empty =>
          simp [A]; rfl
        | @insert b t hbt iht =>
          have hab : b ≠ a := fun h => has (h ▸ Finset.mem_insert_self b t)
          have hat : a ∉ t := fun h => has (Finset.mem_insert_of_mem h)
          let B : Matrix (Fin n) (Fin n) R :=
            (Matrix.of fun i => if i ∈ t then M i - u i • v else M i).updateRow a v
          have hBupd : ((Matrix.of fun i => if i ∈ insert b t then M i - u i • v else M i).updateRow a v) =
              B.updateRow b (M b - u b • v) := by
            ext i j
            by_cases hib : i = b
            · subst hib; simp [B, hab]
            · by_cases hia : i = a
              · subst hia; simp [B, hib]
              · simp [B, hib, hia]
          rw [show A.updateRow a v = B.updateRow b (M b - u b • v) from hBupd]
          rw [sub_eq_add_neg, Matrix.det_updateRow_add]
          have hB_b : B.updateRow b (M b) = B := by
            ext i j
            by_cases hib : i = b
            · subst hib; simp [B, hab, hbt]
            · simp [B, hib]
          have hzero : (B.updateRow b (-(u b • v))).det = 0 := by
            have h1 : B.updateRow b (-(u b • v)) = B.updateRow b ((-u b) • v) := by
              ext i j; by_cases hib : i = b <;> simp [hib]
            rw [h1, Matrix.det_updateRow_smul]
            have h2 : (B.updateRow b v).det = 0 := by
              apply Matrix.det_zero_of_row_eq hab
              ext j
              simp [B, Matrix.updateRow_apply, hab.symm]
            rw [h2, mul_zero]
          rw [hB_b, hzero, add_zero]
          exact iht hat
      rw [hAsame, Finset.sum_insert has]
      ring
  have hfull := hrow Finset.univ
  have hLHS : (Matrix.of fun i => if i ∈ (Finset.univ : Finset (Fin n)) then M i - u i • v else M i) =
      M - Matrix.vecMulVec u v := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hLHS] at hfull
  rw [hfull]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hv : v = ∑ j : Fin n, v j • (Pi.single j (1 : R)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [det_updateRow_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.det_updateRow_smul]
  ring

private lemma derivative_charpoly_eq_sum_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial.derivative A.charpoly =
      ∑ i : Fin n, ((Matrix.charmatrix A).updateRow i (Pi.single i 1)).det := by
  rw [Matrix.charpoly, Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Polynomial.derivative (Equiv.Perm.sign σ • ∏ i : Fin n, Matrix.charmatrix A (σ i) i) =
        ∑ k : Fin n, Equiv.Perm.sign σ •
          ∏ i : Fin n, ((Matrix.charmatrix A).updateRow k (Pi.single k 1)) (σ i) i := by
    intro σ
    simp only [Units.smul_def]
    rw [map_zsmul, Polynomial.derivative_prod_finset, ← Finset.smul_sum]
    congr 1
    rw [← Equiv.sum_comp σ.symm]
    apply Finset.sum_congr rfl
    intro k _
    have hderiv : Polynomial.derivative (Matrix.charmatrix A (σ (σ.symm k)) (σ.symm k)) =
        ((Pi.single k (1 : Polynomial ℂ) : Fin n → Polynomial ℂ) (σ.symm k)) := by
      rw [Equiv.apply_symm_apply]
      by_cases hk : k = σ.symm k
      · rw [← hk, Matrix.charmatrix_apply_eq]
        simp [Pi.single_eq_same]
      · rw [Matrix.charmatrix_apply_ne _ _ _ hk]
        simp [Pi.single_eq_of_ne (Ne.symm hk)]
    rw [hderiv, mul_comm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
    congr 1
    · simp [Matrix.updateRow_apply]
    · apply Finset.prod_congr rfl
      intro i hi
      have hne : σ i ≠ k := by
        intro h
        apply (Finset.mem_erase.mp hi).1
        exact σ.injective (by simp [h])
      simp [Matrix.updateRow_apply, hne]
  rw [Finset.sum_congr rfl (fun σ _ => hterm σ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.det_apply]

private lemma sum_charpoly_add_rank_one {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hsum : ∑ a : Fin n, Q a = 1)
    (hrank : ∀ a : Fin n, (Q a).rank = 1) :
    ∑ a : Fin n, (A + Q a).charpoly =
      (n : ℂ) • A.charpoly - Polynomial.derivative A.charpoly := by
  have hQ : ∀ a : Fin n, (A + Q a).charpoly =
      A.charpoly - ∑ i : Fin n, ∑ j : Fin n,
        Polynomial.C (Q a i j) * ((Matrix.charmatrix A).updateRow i (Pi.single j 1)).det := by
    intro a
    rcases rank_one_outer (Q a) (hrank a) with ⟨u, v, huv⟩
    have hcm : Matrix.charmatrix (A + Q a) =
        Matrix.charmatrix A - Matrix.vecMulVec (fun i => Polynomial.C (u i)) (fun j => Polynomial.C (v j)) := by
      rw [Matrix.charmatrix, Matrix.charmatrix, map_add, sub_sub]
      congr 1
      ext i j
      simp [huv, Matrix.vecMulVec_apply, map_mul]
    rw [Matrix.charpoly, hcm, det_sub_vecMulVec (Matrix.charmatrix A), ← Matrix.charpoly]
    apply congrArg (A.charpoly - ·)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [huv, Matrix.vecMulVec_apply, map_mul]
  refine (Finset.sum_congr rfl fun a _ => hQ a).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hnsmul : n • A.charpoly = (n : ℂ) • A.charpoly := by
    ext d; simp
  rw [hnsmul]
  congr 1
  rw [derivative_charpoly_eq_sum_det, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ a : Fin n, Polynomial.C (Q a i j) * ((Matrix.charmatrix A).updateRow i (Pi.single j 1)).det) =
      Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) i j) * ((Matrix.charmatrix A).updateRow i (Pi.single j 1)).det := by
    intro j
    rw [← Finset.sum_mul, ← map_sum]
    have hij : (∑ a : Fin n, Q a i j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      have := congrFun (congrFun hsum i) j
      simpa [Matrix.sum_apply] using this
    rw [hij]
  rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma dfKUMMu_zero (n : ℕ) : dfKUMMu 0 n = Polynomial.X ^ n := by
  simp [dfKUMMu]

private lemma dfKUMMu_succ (k n : ℕ) (hn : n ≠ 0) :
    dfKUMMu (k + 1) n = dfKUMMu k n - ((1 : ℂ) / (n : ℂ)) • Polynomial.derivative (dfKUMMu k n) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext d
  simp only [dfKUMMu, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hcoeff : ∀ m r : ℕ,
      (∑ i ∈ Finset.range (min m n + 1),
        ((-1 : ℂ) ^ i * (i.factorial : ℂ) * (m.choose i : ℂ) * (n.choose i : ℂ) / (n : ℂ) ^ i) *
          if r = n - i then 1 else 0) =
      if r ≤ n then
        (-1 : ℂ) ^ (n - r) * ((n - r).factorial : ℂ) * (m.choose (n - r) : ℂ) *
          (n.choose (n - r) : ℂ) / (n : ℂ) ^ (n - r)
      else 0 := by
    intro m r
    by_cases hr : r ≤ n
    · simp only [hr, ↓reduceIte]
      by_cases hle : n - r ≤ min m n
      · rw [Finset.sum_eq_single (n - r)]
        · have hrr : n - (n - r) = r := by omega
          rw [hrr]
          simp
        · intro i hi hne
          have hi' : i ≤ n := by
            have := Finset.mem_range.mp hi
            omega
          have hne' : r ≠ n - i := by omega
          simp only [hne', ↓reduceIte, mul_zero]
        · intro h
          exact absurd (Finset.mem_range.mpr (by omega)) h
      · have hgt : m < n - r := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div]
        apply Finset.sum_eq_zero
        intro i hi
        have hi' : i ≤ min m n := by
          have := Finset.mem_range.mp hi
          omega
        have hne' : r ≠ n - i := by omega
        simp only [hne', ↓reduceIte, mul_zero]
    · simp only [hr, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i _
      have hne' : r ≠ n - i := by omega
      simp only [hne', ↓reduceIte, mul_zero]
  rw [hcoeff (k + 1) d, hcoeff k d, hcoeff k (d + 1)]
  by_cases hd : d ≤ n
  · simp only [hd, ↓reduceIte]
    by_cases hd1 : d + 1 ≤ n
    · simp only [hd1, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, n - d = j + 1 := ⟨n - d - 1, by omega⟩
      have hnd1 : n - (d + 1) = j := by omega
      have hd_eq : d + 1 = n - j := by omega
      rw [hj, hnd1]
      have hfac : ((j + 1).factorial : ℂ) = ((j + 1 : ℕ) : ℂ) * (j.factorial : ℂ) := by
        simp [Nat.factorial_succ]
      have hch_k : ((k + 1).choose (j + 1) : ℂ) = (k.choose (j + 1) : ℂ) + (k.choose j : ℂ) := by
        simp [Nat.choose_succ_succ, add_comm]
      have hch_n : ((n - j : ℕ) : ℂ) * (n.choose j : ℂ) = ((j + 1 : ℕ) : ℂ) * (n.choose (j + 1) : ℂ) := by
        have hnat : (n - j) * n.choose j = (j + 1) * n.choose (j + 1) := by
          have := Nat.choose_succ_right_eq n j
          linarith
        exact_mod_cast hnat
      have hd_cast : ((d : ℂ) + 1) = ((n - j : ℕ) : ℂ) := by
        exact_mod_cast hd_eq
      rw [hch_k, hfac, pow_succ' (n : ℂ) j, hd_cast]
      have hpow_ne : (n : ℂ) ^ j ≠ 0 := pow_ne_zero _ hnC
      field_simp [hnC, hpow_ne]
      rw [pow_succ' (-1 : ℂ) j]
      linear_combination ((-1 : ℂ) ^ j * (j.factorial : ℂ) * (k.choose j : ℂ)) * hch_n
    · have hdn : d = n := by omega
      subst hdn
      simp
  · have hd1 : ¬ (d + 1 ≤ n) := by omega
    simp [hd, hd1]

private lemma average_charpoly_eq_dfKUMMu :
    ∀ (k n : ℕ), n ≠ 0 →
      ∀ (P : Fin k → Fin n → Matrix (Fin n) (Fin n) ℂ),
        (∀ x, ∑ a : Fin n, P x a = 1) →
        (∀ x a, (P x a).rank = 1) →
          ((1 : ℂ) / (n : ℂ) ^ k) •
              (∑ j : Fin k → Fin n, (∑ x : Fin k, P x (j x)).charpoly) = dfKUMMu k n := by
  intro k
  induction k with
  | zero =>
    intro n hn P _ _
    simp [dfKUMMu_zero, Matrix.charpoly_zero]
  | succ k ih =>
    intro n hn P hsum hrank
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsplit :
        (∑ j : Fin (k + 1) → Fin n, (∑ x : Fin (k + 1), P x (j x)).charpoly) =
        ∑ j' : Fin k → Fin n, ∑ a : Fin n,
          ((∑ x : Fin k, P x.castSucc (j' x)) + P (Fin.last k) a).charpoly := by
      let e : (Fin (k + 1) → Fin n) ≃ ((Fin k → Fin n) × Fin n) :=
        { toFun := fun j => (fun x => j x.castSucc, j (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun j => by
            ext x
            refine Fin.lastCases ?_ ?_ x
            · simp [Fin.snoc]
            · intro i; simp [Fin.snoc]
          right_inv := fun p => by
            ext x
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j' _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      rw [Fin.sum_univ_castSucc]
      simp [e, Fin.snoc]
    rw [hsplit]
    have hinner : ∀ j' : Fin k → Fin n,
        (∑ a : Fin n, ((∑ x : Fin k, P x.castSucc (j' x)) + P (Fin.last k) a).charpoly) =
        (n : ℂ) • (∑ x : Fin k, P x.castSucc (j' x)).charpoly -
          Polynomial.derivative (∑ x : Fin k, P x.castSucc (j' x)).charpoly := fun j' =>
      sum_charpoly_add_rank_one _ (P (Fin.last k)) (hsum (Fin.last k)) (hrank (Fin.last k))
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum]
    set S := ∑ j' : Fin k → Fin n, (∑ x : Fin k, P x.castSucc (j' x)).charpoly
    have hih : ((1 : ℂ) / (n : ℂ) ^ k) • S = dfKUMMu k n :=
      ih n hn (fun x => P x.castSucc) (fun x => hsum x.castSucc) (fun x a => hrank x.castSucc a)
    rw [dfKUMMu_succ k n hn, ← hih]
    rw [smul_sub, smul_smul, Polynomial.derivative_smul, smul_smul]
    congr 1
    · congr 1
      rw [pow_succ]
      field_simp [hnC]
    · congr 1
      rw [pow_succ]
      field_simp [hnC]

theorem wishpool_solution : wishpool_target_prop := by
  intro k n _ hn P hPVM hrank
  exact average_charpoly_eq_dfKUMMu k n (by omega) P hPVM.1.2 hrank
