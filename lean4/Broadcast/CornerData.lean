import Broadcast.FiniteGrid

namespace Broadcast.Board.Rim

def hor : Bool → Bool → ℕ
  | false, false => 8352
  | false, true => 36992
  | true, false => 8464
  | true, true => 36992
def vert : Bool → Bool → ℕ
  | false, false => 36896
  | false, true => 146
  | true, false => 98816
  | true, true => 32786

def block : Bool → Bool → Bool → List ℕ
  | false, false, false => [2290353616, 3760720452, 34494616740, 8616214728, 2705343556, 35702969858, 17247308418, 4313981074, 1344800968, 17351907334, 9705636932, 2686977092, 34431304354, 17247275076, 2418344082, 1342736452, 17215656084]
  | false, false, true => [9144140930, 34395459732, 2319455364, 8892204194, 17247308418, 2218922184, 4588586192, 17734076484, 36658365508, 2290385042, 9162462340, 34411184265, 3292537924, 4563699858, 17197729992, 1143603284, 4438102546]
  | false, true, false => [8891946018, 173015272, 36526686354, 9144140930, 4437852400, 1143603284, 17197730884, 4563698834, 3292533282, 34411184265, 9162462340, 2291143812, 36658365508, 17734076484, 4572320266, 1145198610, 17247308418]
  | false, true, true => [8616214728, 34494616708, 3760199954, 2290370706, 17215656084, 302287048, 4299690530, 19394758724, 34527548548, 2685472916, 9705636932, 17351905794, 1344800968, 4315975844, 17247306370, 35702969354, 2705342548]
  | true, false, false => [2290353616, 3760199954, 34494616708, 8616214728, 2705343556, 35702969354, 17247308418, 4315979876, 1344800968, 17351905794, 8631899268, 2720026642, 34447823394, 10758407236, 4299690530, 302288002, 17215656084]
  | true, false, true => [9144140930, 34395459732, 2286190692, 8875173897, 17247308418, 2218922184, 4572320266, 17734076484, 36658365508, 2290385042, 9162462340, 34411184265, 3292533282, 4563699858, 17197730884, 1143603284, 8636081220]
  | true, true, false => [8892204194, 2286190692, 34395459732, 9144140930, 4438102546, 1143603284, 17197730884, 4563698834, 3292537924, 34411184265, 9162462340, 2291143812, 36658365508, 17734076484, 4572320266, 104993314, 19345246408]
  | true, true, true => [8616214728, 34494616740, 3760199954, 2290370706, 17215656084, 302286916, 4299690530, 19394758724, 34527548548, 2686977092, 9705636932, 17351905794, 1344800968, 4313981074, 17247308418, 35702969354, 2705342548]

def plan : List (List (Bool × ℤ)) := [
 [(false,0), (false,9), (false,0), (false,0), (true,5), (true,9), (false,0), (false,0), (true,4), (true,9), (false,6), (false,2), (false,2), (false,6), (false,10), (false,1), (false,0)],
 [(false,0), (true,9), (true,13), (false,0), (false,16), (false,0), (false,12), (false,16), (false,12), (false,16), (true,13), (false,10), (true,4), (false,1), (false,10), (true,16), (false,0)],
 [(false,0), (false,0), (true,12), (false,0), (false,16), (false,0), (false,7), (false,7), (false,15), (false,7), (true,12), (false,7), (false,0), (false,15), (false,0), (true,6), (false,0)],
 [(false,6), (false,6), (false,6), (false,6), (false,16), (false,6), (false,6), (false,6), (false,10), (false,6), (false,6), (false,6), (false,6), (true,6), (false,6), (false,6), (false,6)],
 [(true,10), (true,10), (false,13), (false,12), (false,13), (false,13), (false,7), (false,6), (false,15), (false,2), (false,6), (false,10), (false,14), (false,6), (false,5), (false,6), (false,13)],
 [(false,0), (false,4), (true,9), (false,12), (true,9), (false,4), (false,4), (false,4), (false,12), (false,12), (false,6), (false,10), (false,14), (false,1), (false,4), (false,4), (false,13)],
 [(false,0), (false,4), (false,0), (false,12), (false,11), (false,3), (false,7), (false,11), (false,7), (false,11), (false,6), (false,10), (false,6), (false,10), (true,15), (false,4), (false,13)],
 [(false,10), (false,2), (false,6), (false,10), (false,10), (false,12), (false,2), (false,6), (false,10), (false,2), (false,6), (false,10), (false,6), (false,10), (false,2), (false,6), (false,10)],
 [(false,10), (false,1), (true,6), (false,9), (true,6), (true,9), (false,4), (true,6), (false,10), (true,9), (true,6), (false,6), (false,10), (false,10), (false,1), (false,6), (false,10)],
 [(false,0), (false,0), (true,5), (true,5), (true,5), (false,0), (false,0), (false,0), (false,10), (true,9), (false,6), (false,10), (false,10), (false,10), (false,0), (false,4), (false,10)],
 [(false,0), (false,16), (true,4), (false,7), (false,16), (false,16), (false,7), (false,6), (false,7), (false,7), (false,6), (false,6), (false,6), (false,6), (false,0), (false,4), (true,9)],
 [(false,6), (false,15), (false,6), (false,6), (true,6), (false,15), (false,0), (false,6), (true,10), (false,6), (false,6), (false,6), (false,6), (false,6), (false,15), (true,6), (false,6)],
 [(false,6), (false,14), (false,0), (false,4), (true,5), (true,9), (false,0), (false,4), (false,7), (true,9), (false,6), (false,7), (false,6), (false,6), (false,14), (false,6), (false,6)],
 [(false,6), (false,13), (false,0), (false,4), (true,9), (false,13), (false,0), (false,4), (false,4), (true,9), (false,6), (false,6), (false,6), (false,6), (false,6), (false,6), (false,6)],
 [(false,12), (false,4), (false,0), (false,4), (false,4), (false,12), (false,12), (false,3), (false,3), (false,12), (false,6), (false,2), (false,6), (false,6), (false,0), (false,4), (false,4)],
 [(true,10), (false,4), (true,16), (false,4), (false,4), (false,3), (false,2), (false,11), (false,4), (false,2), (true,16), (false,2), (true,7), (true,6), (false,11), (false,4), (true,6)],
 [(false,10), (false,10), (true,15), (false,0), (true,6), (true,10), (false,0), (false,0), (true,5), (true,9), (false,6), (false,10), (false,2), (false,1), (false,10), (false,2), (false,1)]]

end Broadcast.Board.Rim
