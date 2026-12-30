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

public import LeanK6.Moduli.Stacks.GeneralForms.Analytic
public import LeanK6.Moduli.Stacks.GeneralForms.Average
public import LeanK6.Moduli.Stacks.Orbifolds.WeightedLine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open LeanK6.PeriodMaps.Harmonic.Elliptic
open ClosedHermitianForm (coords)
open Topology Filter Metric Set
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal

namespace LeanK6.Divisibility.GeneralForms

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
variable {A B D : Orbifold.Atlas}

theorem Change.fixed {ξ : C(V,A.Obj)} {x : V} (f : Change A ξ ξ x)
    (e : f.φ x = x) (k : A.jump f.base = eqToHom (congrArg (fun y => A.vertex (ξ y)) e.symm))
    (E : LocalSystem A.Orb) (b : E.Z) (h : Normalized E b) (hd : (chart (A:=A) ξ).RegularAt E b x)
    (v : V) :
    (chart (A:=A) ξ).form E b x v = (chart (A:=A) ξ).form E b x (f.tangent v) := by
  have hd' : (chart (A:=A) ξ).RegularAt E b (f.φ x) := e.symm ▸ hd
  have tr {y : V} (w : V) (ey : y = x) (g : ξ x ⟶ ξ y)
      (hg : A.jump g = eqToHom (congrArg (fun t => A.vertex (ξ t)) ey.symm)) :
      E.T (A.jump g) ((chart (A:=A) ξ).form E b y w) = (chart (A:=A) ξ).form E b x w := by
    subst y
    rw [hg,eqToHom_refl,E.id]
  exact ((f.pull E b h hd').2 v).trans (tr _ e _ k)

namespace Teardrop
open Orbifold.WeightedLine

def disk : C(ℂ,Obj) :=
  ⟨fun z => ⟨z,1,Or.inr one_ne_zero⟩,continuous_induced_rng.mpr
    (continuous_id.prodMk continuous_const)⟩

def turn (z : ℂ) : disk z ⟶ disk (-z) :=
  ⟨-1,neg_ne_zero.mpr one_ne_zero,by change -1 * -z = z; ring,
    by change (-1 : ℂ)^2 * 1 = 1; ring⟩

def reflection : Change atlas disk disk 0 where
  U := univ
  near := univ_mem
  φ := fun z => -z
  cont := continuous_neg.continuousOn
  diff := differentiableAt_id.neg
  arrow z _ := turn z
  continuous := by
    apply continuous_induced_rng.mpr
    have c : Continuous (fun z : (Set.univ : Set ℂ) => z.val) := continuous_subtypeVal
    exact (disk.continuous.comp c).prodMk
      ((disk.continuous.comp c.neg).prodMk (continuous_const (y:=(-1:ℂ))))

theorem reflected : reflection.φ 0 = 0 := neg_zero

theorem killed_transition :
    atlas.jump reflection.base = eqToHom (congrArg (fun y => atlas.vertex (disk y)) reflected.symm) := by
  have step (y : ℂ) (g : disk 0 ⟶ disk y) (e : y = 0) (hg : g.val = -1) :
      atlas.jump g = eqToHom (congrArg (fun t => atlas.vertex (disk t)) e.symm) := by
    subst y
    have h : g = involution := Subtype.ext hg
    rw [h,eqToHom_refl]
    exact killed
  exact step _ _ reflected rfl

theorem reflected_tangent (v : ℂ) : reflection.tangent v = -v := by
  change fderiv ℝ (fun z : ℂ => -z) 0 v = -v
  exact DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).neg.fderiv) v

theorem at_pole (E : LocalSystem atlas.Orb) (b : E.Z) (h : Normalized E b)
    (hd : (chart (A:=atlas) disk).RegularAt E b 0) (v : ℂ) :
    (chart (A:=atlas) disk).form E b 0 v = 0 := by
  have k := reflection.fixed reflected killed_transition E b h hd v
  rw [reflected_tangent,map_neg] at k
  refine (smul_eq_zero.mp (show (2 : ℂ) • (chart (A:=atlas) disk).form E b 0 v = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp k)).resolve_left two_ne_zero

theorem nonfaithful : (∀ x : atlas.Obj, Finite (x ⟶ x)) ∧ ¬ Function.Injective (atlas.inertia pole) :=
  ⟨finite_stabilizer,not_injective⟩

end Teardrop


end LeanK6.Divisibility.GeneralForms
end
