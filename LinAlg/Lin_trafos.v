(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)
(*                                                                    *)
(* You should have received a copy of the GNU Lesser General Public   *)
(* License along with this program; if not, write to the Free         *)
(* Software Foundation, Inc., 51 Franklin St, Fifth Floor, Boston, MA *)
(* 02110-1301 USA                                                     *)


(** * Lin_trafos.v *)
Set Implicit Arguments.
Unset Strict Implicit.
(* [rocq-dev] Force the additive [ring >-> monoid_on] coercion path to be
   registered first; see the long comment in LinAlg/vecspaces_verybasic.v.
   Without this the multiplicative path wins and [zero F] elaborates to the
   field's 1. *)
From Algebra Require Export Abelian_group_facts.
Require Export mult_by_scalars.
Require Export sums.

(** - Linear transformations (very initial stuff only) *)

(* [rocq-dev] [Variable] outside a section is now an error; it always behaved
   as [#[local] Parameter], so say that explicitly. *)
#[local] Parameter F : field.
#[local] Parameter V W : vectorspace F.

Record lin_trafo_on (T : Map V W) : Type := 
  {preserve_plus : forall x y : V, T (x +' y) =' T x +' T y in _;
   preserve_mX : forall (c : F) (x : V), T (c mX x) =' c mX T x in _}.

(** %\tocdef{lin\_trafo}% *)
Record lin_trafo : Type := 
  {lin_trafo_map :> Map V W; lin_trafo_on_def : lin_trafo_on lin_trafo_map}.

Fact zerovec_preserving : forall T : lin_trafo, T (zero V) =' (zero W) in _.
intro.
destruct T.
rename lin_trafo_map0 into T.
destruct lin_trafo_on_def0.
(* [rocq-dev] the old chain went through [min one mX -]; with the coercion
   paths fixed the direct route via [0 mX v = 0] works and the old one no
   longer lines up. *)
simpl in |- *.
apply Trans with (T ((zero F) mX (zero V))).
apply Map_compatible_prf; apply Sym; apply Zero_times_a_vector_gives_zero.
apply Trans with ((zero F) mX T (zero V)).
apply preserve_mX0.
apply Zero_times_a_vector_gives_zero.
Qed.

Hint Resolve zerovec_preserving: algebra.

Fact lin_trafo_equation :
 forall T : Map V W,
 lin_trafo_on T ->
 forall (a : F) (x y : V), T (a mX x +' y) =' a mX T x +' T y in _.
intros T H a x y.
destruct H.
apply Trans with (T (a mX x) +' T y); auto with algebra.
Qed.

Hint Resolve lin_trafo_equation: algebra.

Fact lin_trafo_equation' :
 forall T : Map V W,
 (forall (a : F) (x y : V), T (a mX x +' y) =' a mX T x +' T y in _) ->
 lin_trafo_on T.
intros.
constructor.
intros.
apply Trans with (one mX T x +' T y); auto with algebra.
apply Trans with (T (one mX x +' y)); auto with algebra.
apply SGROUP_comp; [ apply MODULE_unit_l | apply Refl ].
(* [rocq-dev] rewritten: the old chain relied on [auto with algebra] closing
   several [min one mX _] steps that it no longer reaches.  Structure: prove
   [T 0 = 0] as a cut, then the [preserve_mX] goal follows from [H] with
   [y := 0]. *)
intros c x.
cut (T (zero V) =' (zero W) in _).
intro HT0.
apply Trans with (T (c mX x +' (zero V))).
apply Map_compatible_prf; apply Sym; apply MONOID_unit_r.
apply Trans with (c mX T x +' T (zero V)).
apply H.
apply Trans with (c mX T x +' (zero W)).
apply SGROUP_comp; [ apply Refl | assumption ].
apply MONOID_unit_r.
apply Trans with (T ((min one) mX (zero V) +' (zero V))).
apply Map_compatible_prf; apply Sym;
 apply Trans with ((zero V) +' (zero V));
 [ apply SGROUP_comp;
   [ apply a_scalar_times_zero_gives_zero | apply Refl ]
 | apply MONOID_unit_r ].
apply Trans with ((min one) mX T (zero V) +' T (zero V)).
apply H.
apply Trans with ((min T (zero V)) +' T (zero V)).
apply SGROUP_comp;
 [ apply Trans with (min (one mX T (zero V)));
   [ apply Mince_minus1 | apply GROUP_comp; apply MODULE_unit_l ]
 | apply Refl ].
apply GROUP_inverse_l.
Qed.

Hint Resolve lin_trafo_equation': algebra.

Fact lin_trafo_of_lin_comb :
 forall T : Map V W,
 lin_trafo_on T ->
 forall (n : Nat) (a : seq n F) (v : seq n V),
 T (sum (mult_by_scalars a v)) =' sum (mult_by_scalars a (comp_map_map T v))
 in _.
intros T H; intros.
induction n.
simpl in |- *.
apply Trans with (Build_lin_trafo H (zero V)); auto with algebra.
apply Trans with (T (sum (mult_by_scalars (hdtl a) (hdtl v)))).
apply Ap_comp; auto with algebra.
apply sum_comp; apply toMap; apply mult_by_scalars_comp; auto with algebra.
apply
 Trans
  with (T (sum (head a mX head v;; mult_by_scalars (Seqtl a) (Seqtl v)))).
unfold hdtl in |- *.
apply Ap_comp; auto with algebra.
apply sum_comp; auto with algebra.
apply
 Trans
  with (T (head a mX head v +' sum (mult_by_scalars (Seqtl a) (Seqtl v))));
auto with algebra.
(* [rocq-dev] [auto with algebra] no longer discharges the [Trans] side
   goal [T (sum (a0;; r)) =' T (a0 +' sum r)]; name [sum_cons]. *)
apply Map_compatible_prf; apply sum_cons.
destruct H.
apply
 Trans
  with
    (T (head a mX head v) +' T (sum (mult_by_scalars (Seqtl a) (Seqtl v))));
 auto with algebra.
apply Trans with (sum (mult_by_scalars (hdtl a) (hdtl (comp_map_map T v))));
auto with algebra.
(* [rocq-dev] [auto with algebra] no longer discharges the second [Trans]
   side goal, which is just [hdtl]-vs-identity under the [sum]. *)
2: (apply sum_comp; apply toMap; apply mult_by_scalars_comp;
     auto with algebra).
unfold hdtl in |- *.
apply
 Trans
  with
    (sum
       (uncurry (MODULE_comp (R:=F) (Mod:=W))
          (couple (head a) (head (comp_map_map T v)));;
        pointwise (uncurry (MODULE_comp (R:=F) (Mod:=W))) 
          (Seqtl a) (Seqtl (comp_map_map T v)))).
apply
 Trans
  with
    (head a mX head (comp_map_map T v) +'
     sum
       (pointwise (uncurry (MODULE_comp (R:=F) (Mod:=W))) 
          (Seqtl a) (Seqtl (comp_map_map T v)))); auto with algebra.
apply SGROUP_comp.
apply Trans with (head a mX T (head v)); auto with algebra.
fold (mult_by_scalars (Seqtl a) (Seqtl (comp_map_map T v))) in |- *.
apply Trans with (sum (mult_by_scalars (Seqtl a) (comp_map_map T (Seqtl v))));
 auto with algebra.
apply sum_comp; auto with algebra.
apply toMap.
apply mult_by_scalars_comp; auto with algebra.
intro.
simpl in |- *.
destruct x.
unfold comp_map_fun in |- *.
apply Ap_comp; auto with algebra.
apply sum_comp; auto with algebra.
Qed.
