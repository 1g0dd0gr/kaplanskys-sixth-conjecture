/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.Cohomology.Sphere.GaugeLoops

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
open Set Atlas Atlas.PathClasses ColoredDisk ColoredDisk.FramedLifts

variable {m n : ℕ}

def cut (a : Fin m → ℝ) (j : Fin (m+1)) : Set ℝ :=
  ⋂ i : Fin m, if i.val < j.val then Ioi (a i) else Iio (a i)

theorem mem_cut {a : Fin m → ℝ} {j : Fin (m+1)} {r : ℝ} :
    r ∈ cut a j ↔ (∀ i : Fin m, i.val < j.val → a i < r) ∧
      (∀ i : Fin m, j.val ≤ i.val → r < a i) := by
  rw [cut,mem_iInter]
  constructor
  · intro h
    constructor
    · intro i hi; simpa [hi] using! h i
    · intro i hi; simpa [not_lt.mpr hi] using! h i
  · rintro ⟨h,k⟩ i
    by_cases hi : i.val < j.val
    · simpa [hi] using! h i hi
    · simpa [hi] using! k i (le_of_not_gt hi)

theorem cut_open (a : Fin m → ℝ) (j : Fin (m+1)) : IsOpen (cut a j) := by
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_Ioi
  · exact isOpen_Iio

theorem cut_convex (a : Fin m → ℝ) (j : Fin (m+1)) : Convex ℝ (cut a j) := by
  apply convex_iInter
  intro i
  split
  · exact convex_Ioi _
  · exact convex_Iio _

theorem cut_unique (a : Fin m → ℝ) {j k : Fin (m+1)} {r : ℝ}
    (hj : r ∈ cut a j) (hk : r ∈ cut a k) : j = k := by
  apply Fin.ext
  by_contra h
  have u (j k : Fin (m+1)) (e : j.val < k.val) (hj : r ∈ cut a j) (hk : r ∈ cut a k) : False := by
    let i : Fin m := ⟨j.val,by omega⟩
    exact (not_lt_of_ge ((mem_cut.mp hj).2 i le_rfl).le) ((mem_cut.mp hk).1 i e)
  rcases lt_or_gt_of_ne h with e | e
  · exact u j k e hj hk
  · exact u k j e hk hj

theorem cut_nonempty (a : Fin m → ℝ) (ord : StrictMono a) (hm : 0<m) (j : Fin (m+1)) :
    (cut a j).Nonempty := by
  by_cases z : j.val = 0
  · let i₀ : Fin m := ⟨0,hm⟩
    refine ⟨a i₀-1,mem_cut.mpr ⟨fun i e => by omega,fun i _ => ?_⟩⟩
    have h := ord.monotone (show i₀ ≤ i by exact Nat.zero_le _)
    linarith
  · by_cases e : j.val=m
    · let i₀ : Fin m := ⟨m-1,by omega⟩
      refine ⟨a i₀+1,mem_cut.mpr ⟨fun i _ => ?_,fun i h => by omega⟩⟩
      have h := ord.monotone (show i ≤ i₀ by change i.val ≤ m-1; omega)
      linarith
    · let lo : Fin m := ⟨j.val-1,by omega⟩
      let hi : Fin m := ⟨j.val,by omega⟩
      have lh := ord (show lo < hi by change j.val-1<j.val; omega)
      refine ⟨(a lo+a hi)/2,mem_cut.mpr ⟨fun i h => ?_,fun i h => ?_⟩⟩
      · have p := ord.monotone (show i ≤ lo by change i.val≤j.val-1; omega)
        linarith
      · have p := ord.monotone (show hi ≤ i from h)
        linarith

theorem cut_cover (a : Fin m → ℝ) (ord : StrictMono a) (r : ℝ) :
    (∀i,r ≠ a i) ↔ ∃ j, r ∈ cut a j := by
  constructor
  · intro ne
    let T (k : ℕ) := ∃ i : Fin m, i.val=k ∧ r<a i
    by_cases h : ∃ k,T k
    · obtain ⟨i,hi,ha⟩ := Nat.find_spec h
      refine ⟨⟨i.val,i.isLt.trans (Nat.lt_succ_self m)⟩,mem_cut.mpr ⟨?_,?_⟩⟩
      · intro k hk
        have hkn : k.val < Nat.find h := by simpa [←hi] using! hk
        have w : ¬ r<a k := fun e => (Nat.find_min h hkn) ⟨k,rfl,e⟩
        exact lt_of_le_of_ne (le_of_not_gt w) (ne k).symm
      · intro k hk
        exact ha.trans_le (ord.monotone (show i ≤ k from hk))
    · refine ⟨Fin.last m,mem_cut.mpr ⟨?_,?_⟩⟩
      · intro i _
        exact lt_of_le_of_ne (le_of_not_gt fun e => h ⟨i.val,i,rfl,e⟩) (ne i).symm
      · intro i hi
        exact (not_le_of_gt i.isLt hi).elim
  · rintro ⟨j,hj⟩ i e
    by_cases lt : i.val<j.val
    · exact (ne_of_gt ((mem_cut.mp hj).1 i lt)) e
    · exact (ne_of_lt ((mem_cut.mp hj).2 i (le_of_not_gt lt))) e

def plane (a : Fin m → ℝ) : Set ℂ := {z | ∀ i,z ≠ (a i:ℂ)}

def slits (a : Fin m → ℝ) (ord : StrictMono a) (hm : 0<m) :
    Slits (plane a) (Fin (m+1)) where
  cut := cut a
  center j := (cut_nonempty a ord hm j).choose
  open_cut := cut_open a
  convex := cut_convex a
  mem j := (cut_nonempty a ord hm j).choose_spec
  unique _ _ _ := cut_unique a
  covered z := by
    by_cases h : z.im = 0
    · have nz : z ∈ plane a ↔ ∀i,z.re ≠ a i := by
        simp only [plane,mem_setOf,ne_eq,Complex.ext_iff,Complex.ofReal_re,Complex.ofReal_im,h,
          and_true]
      simpa only [nz,h,ne_eq,not_true_eq_false,false_or] using! cut_cover a ord z.re
    · have ha : z ∈ plane a := fun i e => h (by simpa using! congrArg Complex.im e)
      exact iff_of_true ha (Or.inl h)

theorem origin_formula (j : Fin m) : (Geo.origin m).val j = (j.val:ℂ)*(1+Complex.I) := by
  apply Complex.ext <;> simp [Geo.origin,Complex.mul_re,Complex.mul_im]

theorem normalize_start_formula (i : Fin (n+2)) :
    normalized (startPoint (n+3)) i = ((2-2/((i.val:ℝ)+1):ℝ):ℂ) := by
  have h1 : 1+Complex.I ≠ 0 := fun e => by
    have h := congrArg Complex.re e
    norm_num at h
  have h2 : (i.val:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i.val)
  have hp : poleOf (startPoint (n+3)) = 2 := by
    change ((Geo.origin _).val ((1 : Fin (n+2)).succ) - (Geo.origin _).val 0) /
      ((Geo.origin _).val ((1 : Fin (n+2)).succ) - (Geo.origin _).val ((0 : Fin (n+2)).succ)) = _
    simp only [origin_formula]
    have e0 : ((0 : Fin (n+3)).val:ℂ)=0 := by simp
    have e1 : (((0 : Fin (n+2)).succ).val:ℂ)=1 := by simp
    have e2 : (((1 : Fin (n+2)).succ).val:ℂ)=2 := by
      have h : (1 : Fin (n+2)).val = 1 := Fin.val_one (n+1)
      rw [Fin.val_succ,h]
      norm_num
    rw [e0,e1,e2]
    field_simp [show (2:ℂ)*(1+Complex.I)-1*(1+Complex.I)=1+Complex.I by ring,h1]
    <;> ring
  change poleOf (startPoint _) + poleOf (startPoint _) *
    ((Geo.origin _).val 0-(Geo.origin _).val ((0:Fin (n+2)).succ)) /
    ((Geo.origin _).val i.succ-(Geo.origin _).val 0) = _
  rw [hp]
  simp only [origin_formula, Fin.val_zero, Fin.val_succ,Nat.cast_succ,Nat.cast_zero,
    Nat.cast_one,zero_mul,sub_zero,Complex.ofReal_sub,Complex.ofReal_ofNat,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  field_simp [h1,h2]
  <;> ring


theorem ring_concat {S : Set ℂ} {J : Type} (D : Slits S J) (i j k : J) :
    D.ring i k = D.ring i j * D.ring j k := by
  rw [Slits.ring,Slits.ring,Slits.ring,← PathClasses.trans]
  symm
  apply PathClasses.hom
  let p := D.channel k
  let q := D.channel j
  let r := (D.channel i).symm
  change ((p.trans q.symm).trans (q.trans r)).Homotopy (p.trans r)
  have a := Path.Homotopy.transAssoc p q.symm (q.trans r)
  have b := Path.Homotopy.transAssoc q.symm q r
  have c : (q.symm.trans q).Homotopy (Path.refl D.lower) := by
    simpa only [Path.symm_symm] using! (Path.Homotopy.reflTransSymm q.symm).symm
  exact a.trans ((Path.Homotopy.refl p).hcomp
    (b.symm.trans ((c.hcomp (Path.Homotopy.refl r)).trans (Path.Homotopy.reflTrans r))))

theorem generated_adjacent {S : Set ℂ} (D : Slits S (Fin (m+1))) :
    Subgroup.closure (Set.range (fun i : Fin m => D.ring i.castSucc i.succ)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← D.generate 0,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  induction i using Fin.induction with
  | zero =>
    have e : D.ring 0 0 = 1 := by
      rw [Slits.ring,← PathClasses.hom (Path.Homotopy.reflTransSymm _),PathClasses.refl]
    rw [e]
    exact Subgroup.one_mem _
  | succ i ih =>
    rw [ring_concat D 0 i.castSucc i.succ]
    exact Subgroup.mul_mem _ ih (Subgroup.subset_closure (Set.mem_range_self i))


def startMark (n : ℕ) (i : Fin (n+2)) : ℝ := 2-2/((i.val:ℝ)+1)

theorem startMark_strictMono (n : ℕ) : StrictMono (startMark n) := by
  intro i j h
  have lt : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast h
  have p : 0<(i.val:ℝ)+1 := by positivity
  have l := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<2) p (show (i.val:ℝ)+1<(j.val:ℝ)+1 by linarith)
  unfold startMark
  linarith

theorem startMark_coe (i : Fin (n+2)) :
    (norm (startPoint (n+3))).1.val i = (startMark n i:ℂ) :=
  normalize_start_formula i

def startPlaneHomeo (n : ℕ) : plane (startMark n) ≃ₜ PolePlane (norm (startPoint (n+3))) := by
  refine Homeomorph.setCongr (s := plane (startMark n))
    (t := {z : ℂ | ∀ i, z ≠ (norm (startPoint (n+3))).1.val i}) ?_
  ext z
  change (∀i,z ≠ (startMark n i:ℂ)) ↔ (∀ i,z ≠ (norm (startPoint (n+3))).1.val i)
  simp only [startMark_coe]

def startSlits (n : ℕ) := slits (startMark n) (startMark_strictMono n) (by omega)


end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.RealCuts
