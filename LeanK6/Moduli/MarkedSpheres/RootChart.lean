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

public import LeanK6.Moduli.MarkedSpheres.Neighbourhood

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] {x : Stable m r} {C : Tree m}

theorem phase_lift {u v : ℂ} (eq : u ^ r = v ^ r) :
    ∃ a : Phase r, a.val.val * u = v := by
  by_cases h : u = 0
  · have e : v = 0 := (pow_eq_zero_iff (NeZero.ne r)).mp (eq.symm.trans (by rw [h,zero_pow (NeZero.ne r)]))
    exact ⟨1,by simp [h,e]⟩
  have hn : v ≠ 0 := fun k => pow_ne_zero r h (eq.trans (by rw [k,zero_pow (NeZero.ne r)]))
  refine ⟨⟨Units.mk0 _ (div_ne_zero hn h),(mem_rootsOfUnity' r _).mpr ?_⟩,?_⟩
  · rw [Units.val_mk0,div_pow,← eq,div_self (pow_ne_zero r h)]
  exact div_mul_cancel₀ v h

namespace Chart
variable (c : Chart C x)

def base : Set (Curves m) := forget '' c.U

theorem base_open : IsOpen c.base := forget_open _ c.open_U

theorem base_center : C.classOf ∈ c.base := by
  exact ⟨x,c.center,Curves.injective ((coords_forget x).trans c.represents)⟩

def space : Set (Curves m × (C.Node → ℂ)) :=
  {p | p.1 ∈ c.base ∧ ∀ V, p.2 V ^ r = C.normals p.1 V}

def read (y : c.U) : c.space :=
  ⟨(forget y.val,C.parameters y.val),
    ⟨⟨y.val,y.property,rfl⟩,fun V => (Tree.axis V).power (c.small (c.sub y.property))⟩⟩

def tabulate (y : c.K) : Curves m × (C.Node → ℂ) := (forget y.val,C.parameters y.val)

theorem injective : Function.Injective c.tabulate := by
  intro y z e
  obtain ⟨g,hg⟩ := orbit_iff.mpr (show forget y.val = forget z.val from congrArg Prod.fst e)
  have fix := c.separate g y.val y.property (hg.symm ▸ z.property)
  obtain ⟨w,hw⟩ := Tree.install_onto (constant_phase c.represents fix)
  have rwz : rotate (C.install r w) y.val = z.val := by rw [hw,hg]
  exact Subtype.ext ((Tree.rotation_fix (c.small y.property) w
    (rwz.symm ▸ (show C.parameters z.val = C.parameters y.val from congrArg Prod.snd e.symm))).symm.trans rwz)

theorem embedding : IsEmbedding c.tabulate := by
  let _ : CompactSpace c.K := isCompact_iff_compactSpace.mp c.compact
  have cont : Continuous c.tabulate := by
    refine ((quotient (m:=m) (r:=r)).continuous.comp continuous_subtypeVal).prodMk ?_
    refine continuous_pi fun V => continuous_iff_continuousAt.mpr fun y => ?_
    exact ((Tree.axis V).continuous (c.small y.property)).comp continuous_subtypeVal.continuousAt
  exact (cont.isClosedEmbedding c.injective).isEmbedding

theorem smaller_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s t : Set X} {u : Set Y} {f : t → Y} (e : IsEmbedding f) (inc : s ⊆ t)
    {g : s → u} (eq : ∀ z, (g z).val = f (Set.inclusion inc z)) : IsEmbedding g := by
  have p : IsEmbedding (Subtype.val ∘ g) := by
    rw [show Subtype.val ∘ g = f ∘ Set.inclusion inc from funext eq]
    exact e.comp (IsEmbedding.inclusion inc)
  have cont : Continuous g := p.continuous.subtype_mk fun z => (g z).property
  exact IsEmbedding.of_comp cont continuous_subtypeVal p

theorem read_embedding : IsEmbedding c.read :=
  smaller_embedding c.embedding c.sub fun _ => rfl

theorem read_surjective (hm : 2 ≤ m) : Function.Surjective c.read := by
  rintro ⟨⟨q,u⟩,b,p⟩
  obtain ⟨y,hy,rfl⟩ := (show q ∈ forget '' c.U from b)
  have h := c.small (c.sub hy)
  have lift (V : C.Node) : ∃ a : Phase r, a.val.val * C.parameters y V = u V :=
    phase_lift (((Tree.axis V).power h).trans (p V).symm)
  choose a ha using lift
  obtain ⟨w,hw⟩ := (C.roots r hm).surjective (1,a)
  have fix := fix_of_constant c.represents (Tree.install_constant w)
  refine ⟨⟨rotate (C.install r w) y,c.stable _ fix y hy⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact same_curve.mpr (project_rotate _ _)
  change C.parameters (rotate (C.install r w) y) = u
  funext V
  rw [Tree.parameters_action hm h,hw]
  exact ha V

def homeomorph (hm : 2 ≤ m) : c.U ≃ₜ c.space :=
  c.read_embedding.toHomeomorphOfSurjective (c.read_surjective hm)

end Chart

end LeanK6.Divisibility.Moduli
end
