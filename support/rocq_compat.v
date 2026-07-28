(* This program is free software; you can redistribute it and/or      *)
(* modify it under the terms of the GNU Lesser General Public License *)
(* as published by the Free Software Foundation; either version 2.1   *)
(* of the License, or (at your option) any later version.             *)
(*                                                                    *)
(* This program is distributed in the hope that it will be useful,    *)
(* but WITHOUT ANY WARRANTY; without even the implied warranty of     *)
(* MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the      *)
(* GNU General Public License for more details.                       *)

(** %\subsection*{ support :  rocq\_compat.v }%*)
(** - Compatibility shims for names that the Rocq standard library used to export
 from [Arith] and no longer does.  Each lemma below restates the original
 statement verbatim, so call sites -- including argument order and implicit
 status -- are unaffected.  Stating them rather than aliasing the modern [Nat.*]
 lemmas is deliberate: several of the modern replacements are bi-implications
 ([Nat.lt_succ_r], [Nat.succ_lt_mono], [Nat.add_lt_mono_l]) or have the equation
 oriented the other way ([Nat.sub_diag] vs [minus_n_n]), so an alias would
 silently change how these names behave under [rewrite] and [apply]. *)

From Stdlib Require Import Arith Lia.

Lemma le_O_n : forall n : nat, 0 <= n.
Proof. lia. Qed.

Lemma le_antisym : forall n m : nat, n <= m -> m <= n -> n = m.
Proof. lia. Qed.

Lemma le_lt_n_Sm : forall n m : nat, n <= m -> n < S m.
Proof. lia. Qed.

Lemma le_lt_or_eq : forall n m : nat, n <= m -> n < m \/ n = m.
Proof. lia. Qed.

Lemma le_not_lt : forall n m : nat, n <= m -> ~ m < n.
Proof. lia. Qed.

Lemma le_or_lt : forall n m : nat, n <= m \/ m < n.
Proof. lia. Qed.

Lemma le_plus_minus : forall n m : nat, n <= m -> m = n + (m - n).
Proof. lia. Qed.

Lemma lt_O_Sn : forall n : nat, 0 < S n.
Proof. lia. Qed.

Lemma lt_S : forall n m : nat, n < m -> n < S m.
Proof. lia. Qed.

Lemma lt_S_n : forall n m : nat, S n < S m -> n < m.
Proof. lia. Qed.

Lemma lt_irrefl : forall n : nat, ~ n < n.
Proof. lia. Qed.

Lemma lt_le_trans : forall n m p : nat, n < m -> m <= p -> n < p.
Proof. lia. Qed.

Lemma lt_n_O : forall n : nat, ~ n < 0.
Proof. lia. Qed.

Lemma lt_n_S : forall n m : nat, n < m -> S n < S m.
Proof. lia. Qed.

Lemma lt_n_Sn : forall n : nat, n < S n.
Proof. lia. Qed.

Lemma lt_not_le : forall n m : nat, n < m -> ~ m <= n.
Proof. lia. Qed.

Lemma lt_plus_trans : forall n m p : nat, n < m -> n < m + p.
Proof. lia. Qed.

Lemma minus_n_n : forall n : nat, 0 = n - n.
Proof. lia. Qed.

Lemma plus_Snm_nSm : forall n m : nat, S n + m = n + S m.
Proof. lia. Qed.

Lemma plus_lt_compat_l : forall n m p : nat, n < m -> p + n < p + m.
Proof. lia. Qed.

Lemma plus_lt_reg_l : forall n m p : nat, p + n < p + m -> n < m.
Proof. lia. Qed.

Lemma nat_total_order : forall n m : nat, n <> m -> n < m \/ m < n.
Proof. lia. Qed.

Lemma S_pred : forall n m : nat, m < n -> n = S (Init.Nat.pred n).
Proof. lia. Qed.
