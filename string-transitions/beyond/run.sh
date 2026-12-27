set -eu
g++ -std=c++17 -O3 -shared -fPIC cubes.cpp -o cubes.so
for n in 3 9 15 17 19 21 27 29 31 33 35 37 39 41 43 45 47 49 ; do
    case "$n" in
       41|43) python -B cert.py "control_$n.txt" "$n" 13 3 ;;
       *) python -B cert.py "control_$n.txt" "$n" 11 2 ;;
    esac
done
