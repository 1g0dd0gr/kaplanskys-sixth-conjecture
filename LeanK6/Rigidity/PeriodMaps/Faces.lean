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

public import LeanK6.Rigidity.PeriodMaps.OpenStalk

@[expose] public section

/-!
# Naturality of the local image calculation on ordered faces

In a fixed ordered normal-crossing chart a face corresponds to coordinates that cease
to vanish. The cochain map discards entries involving these coordinates. These maps
preserve identities and composition, commute with ambient parallel transport and
respect the simultaneous invariants in degree zero. The maps from ordinary sections to
local image complexes are therefore natural for face inclusions.
-/

noncomputable section
namespace LeanK6.PeriodMaps.ImageComplex

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [CommGroup G]

inductive Face {G : Type*} : List G → List G → Type _
  | nil : Face [] []
  | drop {l m : List G} (a : G) (e : Face l m) : Face (a::l) m
  | keep {l m : List G} (a : G) (e : Face l m) : Face (a::l) (a::m)

namespace Face

variable {l m k : List G}

def refl : (l : List G) → Face l l
  | [] => nil
  | a::l => keep a (refl l)

def thenFace : {l m k : List G} → Face l m → Face m k → Face l k
  | _,_,_,nil,nil => nil
  | _,_,_,drop a e,f => drop a (thenFace e f)
  | _,_,_,keep a e,drop _ f => drop a (thenFace e f)
  | _,_,_,keep a e,keep _ f => keep a (thenFace e f)

/-- Restriction. Bit strings of incorrect length already have
coefficient zero for Good cochains. -/
def res : {l m : List G} → Face l m → Cube V → Cube V
  | _,_,nil,c => c
  | _,_,drop _ e,c => res e (side false c)
  | _,_,keep _ e,c => pair (res e (side false c)) (res e (side true c))

section Restriction
omit [CommGroup G]

theorem res_comp (e : Face l m) (f : Face m k) (c : Cube V) :
    (e.thenFace f).res c = f.res (e.res c) := by
  induction e generalizing k c with
  | nil => cases f; rfl
  | drop a e ih => exact ih f _
  | keep a e ih =>
    cases f with
    | drop _ f => exact ih f _
    | keep _ f =>
      simp only [thenFace,res,fst_pair,snd_pair,ih]

theorem res_sub (e : Face l m) (c z : Cube V) :
    e.res (c-z) = e.res c - e.res z := by
  induction e generalizing c z with
  | nil => rfl
  | drop a e ih => exact ih _ _
  | keep a e ih =>
    apply cube_ext
    · simp [res,pair]
    · exact ih _ _
    · exact ih _ _

theorem res_zero (e : Face l m) : e.res (0:Cube V) = 0 := by
  simpa using e.res_sub (0 : Cube V) 0

theorem res_op (e : Face l m) (f : Module.End K V) (c : Cube V) :
    e.res (op f c) = op f (e.res c) := by
  induction e generalizing c with
  | nil => rfl
  | drop a e ih => exact ih _
  | keep a e ih =>
    apply cube_ext
    · exact (map_zero f).symm
    · exact ih _
    · exact ih _

theorem res_grade (e : Face l m) (q : ℕ) (c : Cube V) :
    e.res (part q c) = part q (e.res c) := by
  induction e generalizing q c with
  | nil => rfl
  | drop a e ih => rw [res,side_false,ih,res]
  | keep a e ih =>
    rw [res,res]
    apply cube_ext
    · cases q <;> simp [part,pair]
    · rw [fst_pair,side_false,side_false,fst_pair,ih]
    · cases q with
      | zero => rw [snd_pair,true_zero,true_zero,res_zero]
      | succ q => rw [snd_pair,side_true,side_true,snd_pair,ih]

theorem res_constant (e : Face l m) (x : V) :
    e.res (constant l x) = constant m x := by
  induction e with
  | nil => rfl
  | drop a e ih => rw [res,side_const,fst_pair,ih]
  | keep a e ih => rw [res,side_const,fst_pair,snd_pair,ih,res_zero,side_const]

theorem res_base (e : Face l m) (c : Cube V) : e.res c (base m) = c (base l) := by
  induction e generalizing c with
  | nil => rfl
  | drop a e ih => rw [res,ih,base_cons]; rfl
  | keep a e ih => rw [res,base_cons,base_cons,pair,ih]; rfl

end Restriction

variable (T : G →* Module.End K V)

theorem res_good (e : Face l m) {c : Cube V} (hc : Good T l c) : Good T m (e.res c) := by
  induction e generalizing c with
  | nil => exact hc
  | drop a e ih => exact ih hc.2.1
  | keep a e ih =>
    obtain ⟨_,p,w,r,z⟩ := hc
    refine ⟨rfl,ih p,e.res w,ih r,?_⟩
    rw [res,snd_pair,z,res_op]

theorem res_refl {c : Cube V} (hc : Good T l c) : (refl l).res c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨cn,p,w,r,z⟩ := hc
    rw [refl,res]
    apply cube_ext
    · exact cn.symm
    · exact ih p
    · rw [snd_pair,z,res_op,ih r]

theorem res_d (e : Face l m) (c : Cube V) : e.res (d T l c) = d T m (e.res c) := by
  induction e generalizing c with
  | nil => rfl
  | drop a e ih => exact ih _
  | keep a e ih =>
    rw [res,d,fst_pair,snd_pair,res_sub,res_op,ih,ih,res,d,fst_pair,snd_pair]

theorem res_closed (e : Face l m) {c : Cube V} (closed : d T l c = 0) :
    d T m (e.res c) = 0 := by rw [← res_d,closed,res_zero]

theorem res_mem (e : Face l m) (c : H0 T l) : e.res c.val ∈ H0 T m :=
  ⟨e.res_good T c.property.1,by rw [← res_grade,c.property.2.1],e.res_closed T c.property.2.2⟩

/-- The resulting map in degree zero is just the inclusion of
invariants expressed as a statement on the representing cochains. -/
theorem natural (e : Face l m) (c : H0 T l) :
    e.res c.val = constant m (c.val (base l)) :=
  (cocycle_zero T ⟨e.res c.val,e.res_mem T c⟩).trans
    (congrArg (constant m) (e.res_base c.val))


theorem transport (e : Face l m) {c : Cube V} (hc : Good T l c) (g : G) :
    Good T m (op (T g) (e.res c)) ∧
    e.res (d T l (op (T g) c)) = op (T g) (d T m (e.res c)) := by
  have h : Compatible T (T g) := fun a =>
    ((Commute.all g a).map T).sub_right (Commute.one_right _)
  exact ⟨good_map T h (e.res_good T hc),by rw [d_map T h, res_op, res_d]⟩

omit [CommGroup G] in
theorem subset (e : Face l m) : ∀ g ∈ m, g ∈ l := by
  induction e with
  | nil => simp
  | drop a e ih => exact fun g hg => List.mem_cons_of_mem _ (ih g hg)
  | keep a e ih =>
    intro g h
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih g h)

def invariants (l : List G) : Submodule K V := ⨅ g ∈ l, LinearMap.ker (δ T g)

theorem invariant_iff (x : V) : x ∈ invariants T l ↔ ∀ a ∈ l, T a x = x := by
  simp only [invariants,Submodule.mem_iInf,LinearMap.mem_ker,δ,LinearMap.sub_apply,
    one_apply_eq_self,sub_eq_zero]

def specialize (e : Face l m) : invariants T l →ₗ[K] invariants T m :=
  Submodule.inclusion (by
    intro x h
    exact (invariant_iff T _).mpr fun g hg => (invariant_iff T _).mp h g (e.subset g hg))

def restrict0 (e : Face l m) : H0 T l →ₗ[K] H0 T m where
  toFun c := ⟨e.res c.val,e.res_mem T c⟩
  map_add' c z := by
    apply Subtype.ext
    change e.res (c.val + z.val) = e.res c.val + e.res z.val
    have h := e.res_sub c.val (0 - z.val)
    rw [e.res_sub 0 z.val, res_zero] at h
    simpa using h
  map_smul' a c := Subtype.ext (e.res_op (a • (1 : Module.End K V)) c.val)

variable [CharZero K] (r : ℕ) (hr : r ≠ 0) (tors : ∀ a, T a ^ r = 1)

def compare (l : List G) : H0 T l ≃ₗ[K] invariants T l where
  toFun c := ⟨c.val (base l),(invariant_iff T _).mpr
    (decompose T r hr tors c.property.1 c.property.2.2).1⟩
  invFun x := ⟨constant l x.val,by
    have h := const_good T l x.val
    refine ⟨h,?_,const_closed T _ _ ((invariant_iff T _).mp x.property)⟩
    rw [at_zero T h]
    simp [constant]⟩
  left_inv c := Subtype.ext (cocycle_zero T c).symm
  right_inv x := Subtype.ext (show constant _ x.val (base l) = x.val by simp [constant])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hr tors in
/-- Naturality square between the two models on all ordered faces. -/
theorem compare_natural (e : Face l m) :
    (compare T r hr tors m).toLinearMap.comp (e.restrict0 T) =
    (e.specialize T).comp (compare T r hr tors l).toLinearMap := by
  apply LinearMap.ext
  intro c
  exact Subtype.ext (e.res_base c.val)

end Face
end LeanK6.PeriodMaps.ImageComplex
